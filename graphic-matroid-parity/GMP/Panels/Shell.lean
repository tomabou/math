import GMP.Panels.Packet
import GMP.Certificates
import UMP.HIShellSurfaceRun
import UMP.HIShellActive

/-!
# Decoding a panel selection through a frozen shell contract

Arbitrary old exits, including zero copies, are allowed. The most recent
exit of each nonempty group must be its cofactor. The length of the
decoded proposal follows from the enumeration of slots. It is not a
separate assumption on the decoder.
-/

namespace GMP.Panels.Shell

open UMP UMP.HI UMP.HI.Face.Stair UMP.Shell.Chain
open Matrix Finset Sum
open scoped symmDiff

variable {I E : Type} {m r k n : ℕ} [Fintype I] [DecidableEq I]

abbrev Frame (h : I → ℕ) (D : Finset (Fin r)) := V (Slots h) ↥D

/-- A value for every occupied step, including earlier choices no longer exposed. -/
abbrev Display (h : I → ℕ) (E : Type) := Slots h → E

variable {h : I → ℕ} {D : Finset (Fin r)} {w : Display h E}

def item (w : Display h E) (j : Slots h) : Face.Stair.Choice I E :=
  (owner j,level j,w j)

def address (D : Finset (Fin r)) (w : Display h E) :=
  choose (item w) (Subtype.val : ↥D → Fin r)

def selected (B : Face.Stair.Table I E Bit r) (D : Finset (Fin r)) (w : Display h E) :
    Matrix (Frame h D) (Frame h D) Bit :=
  (full B).submatrix (address D w) (address D w)

def Terminal (g : Fin m → I) (x : I → Selection m → E) (Q : Selection m)
    (w : Display h E) : Prop :=
  ∀ j : Slots h, j.2.val + 1 = h j.1 → w j = x j.1 (part g Q j.1)

variable {g : Fin m → I} {x : I → Selection m → E} {Q : Selection m}
  {B : Face.Stair.Table I E Bit r} {start : I → ℕ} {d : ℕ}

/-- Forced private links make every intermediate value irrelevant. -/
theorem Terminal.compress (last : Terminal g x Q w) :
    (selected B D w).det = (boundary B x g h D Q).det := by
  rw [selected,full,address,restrict_expanded]
  let A := restrict B (item w) (Subtype.val : ↥D → Fin r)
  change (expanded (owner (h := h)) level A).det = _
  rw [det_expanded _ _ _ (initial h)]
  suffices eq : (Sum.map id (Sum.map (item w) (Subtype.val : ↥D → Fin r))) ∘
      (fun u : Ends h D => UMP.Shell.Chain.project owner u.val) = site x g h D Q by
    unfold compressed A UMP.Shell.Chain.restrict boundary
    rw [submatrix_submatrix,eq]
  funext u
  obtain ⟨a,ha⟩ := u
  rcases a with j | (j | z)
  · rfl
  · change inr (inl (j.1,j.2.val,w j)) =
      (inr (inl (j.1,j.2.val,x j.1 (part g Q j.1))) : Coord I E r)
    rw [last j ((last_iff h D j).mp ha)]
  · rfl

def levels (start : I → ℕ) (d : ℕ) (h : I → ℕ) (D : Finset (Fin r)) : Frame h D → ℕ :=
  age owner level start (fun _ => 0) d

omit [Fintype I] in
theorem skew (hs : ∀ i j, B i j = -B j i) (i j : Frame h D) :
    selected B D w i j = -selected B D w j i :=
  Layout.full_skew hs _ _

omit [Fintype I] in
theorem grade (cap : ∀ j : Slots h, start j.1 + j.2.val < d)
    (tight : Complementary d (Layout.stage start d) B) :
    Complementary d (levels start d h D) (selected B D w) := by
  rw [selected,full,address,restrict_expanded]
  apply expand_tight
  · intro p
    change start p.1 + p.2.val ≤ d
    exact (cap p).le
  · intro i j ne
    rcases i with i|(i|i) <;> rcases j with j|(j|j) <;> exact tight _ _ ne

open Program
variable {ds : List ℕ} {a : Matrices n ds} {ps : List (Pick n ds)}

theorem slots (g : Fin m → I) (Q : Selection m) :
    Fintype.card (Slots (size g Q)) = Q.card := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,volume]

theorem volume_of_wiring (eq : size g Q = h)
    (wire : (packet n ds a ps).Wiring k (levels start (2*k+1) h D) (selected B D w))
    (released : D.card = 2*ps.length) : Q.card = ps.length * (2*k+1) := by
  have counts := Fintype.card_congr wire.place
  have len := wire.depth
  rw [packet_depth] at len
  have hs := slots g Q
  rw [eq] at hs
  simp only [Frame,V,Fintype.card_sum,packet_size,len,hs,Fintype.card_coe,released] at counts
  nlinarith

open UMP.Augment UMP.Dictionary GMP.Certificate
variable {A : PairMatrix Bit r m} {s : Selection m} {Z W : Finset (Fin r)}
  {hZ : Completed A s Z}

/-- Only matched positions and equality of local entries are required of
the wiring. The resulting equivalence also handles singular proposals. -/
theorem pivot [AddCommGroup E] [Module Bit E] (contract : Contracts B g x hZ k)
    (law : Law B) (tight : Complementary (2*k+1) (Layout.stage start (2*k+1)) B)
    (sub : W ⊆ Z) (released : (Z \ W).card = 2*ps.length) (eq : size g Q = h)
    (cap : ∀ j : Slots h, start j.1 + j.2.val < 2*k+1) (last : Terminal g x Q w)
    (wire : (packet n ds a ps).Wiring k (levels start (2*k+1) h (Z \ W))
      (selected B (Z \ W) w)) :
    Cumulative n ds a ps ↔ (packet n ds a ps).sources ∧ PivotOK hZ (s ∆ Q) W := by
  have count := volume_of_wiring eq wire released
  rw [wired wire (grade cap tight) (skew law.skew),last.compress]
  exact and_congr_right (fun _ => (contract ps.length W sub released Q count h eq).symm)

theorem exchange [AddCommGroup E] [Module Bit E] (contract : Contracts B g x hZ k)
    (law : Law B) (tight : Complementary (2*k+1) (Layout.stage start (2*k+1)) B)
    (sub : W ⊆ Z) (released : (Z \ W).card = 2*ps.length) (eq : size g Q = h)
    (cap : ∀ j : Slots h, start j.1 + j.2.val < 2*k+1) (last : Terminal g x Q w)
    (wire : (packet n ds a ps).Wiring k (levels start (2*k+1) h (Z \ W))
      (selected B (Z \ W) w)) (regular : Cumulative n ds a ps) :
    Exchange hZ (s ∆ Q) W ps.length (2*k+1) := by
  have hp := ((pivot contract law tight sub released eq cap last wire).mp regular).2
  have count := volume_of_wiring eq wire released
  have hs : (s ∆ Q).card = s.card + ps.length := by
    have := hZ.2
    have := ((pivot_iff hZ).mp hp).2.2
    have := card_le_card sub
    rw [card_sdiff_of_subset sub] at released
    omega
  apply Exchange.of_tight hZ ((pivot_iff hZ).mp hp).2 sub
  refine ⟨((pivot_iff hZ).mp hp).2.independent,hs,?_⟩
  rw [← volume_delta g,symmDiff_symmDiff_cancel_left,volume,count]

end GMP.Panels.Shell
