import NR15.Tier.CollectCost

/-!
A bundle is at most b+1 actual greedy labels. The compact axes and the
word signatures are computed from the sparse lists, never from an
unknown cover or from the proof-only total order on all selections.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 NR15.Tier.Stream Compare Sparse Matrix
variable {F W : Type} [Field F] {x : Input F} {n : ℕ} {L : Mem Ids}

def width (x : Input F) := black x + 1

def labels (x : Input F) (n : ℕ) (L : Mem Ids) (i : Fin n) : Labels x :=
  touched (even x).pairs (L i.val)

abbrev pack (x : Input F) (n : ℕ) (L : Mem Ids) : Layout F :=
  ⟨x,n,(collect (even x).pairs true L n).1,flags (even x).pairs n L⟩

def cap (x : Input F) :=
  20 * width x + Compare.allowance (width x) (4*width x) (depth x)

omit [Field F] in
theorem width_pos (x : Input F) : 0 < width x := Nat.succ_pos _

theorem cap_le (x : Input F) : width x ≤ cap x := by unfold cap; omega

theorem cap_pos (x : Input F) : 0 < cap x := (width_pos _).trans_le (cap_le _)

theorem numbering (pos : 0 < limit x) (n : ℕ) (L : Mem Ids) :
    (pack x n L).Numbering (labels x n L) (collect (even x).pairs true L n).2 := by
  refine ⟨pos,collect_valid _ _ _ _,fun i => total_covers i.isLt,?_⟩
  intro i j
  change flags _ n L i.val j.val = _
  rw [flags,tab_in _ _ i.isLt]
  exact tabulate_eq _ _ _

structure Ready (x : Input F) (n : ℕ) (L : Mem Ids) : Prop where
  pos : 0 < n
  count : n ≤ width x
  valid : (pack x n L).batch.Valid
  span : (pack x n L).batch.span ≤ cap x
  block : (pack x n L).b*(pack x n L).b ≤ cap x

def GreedySet (x : Input F) (n : ℕ) (L : Mem Ids) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (K : Matrix (B x) W F) (f : B x ⊕ W → F) (leg : Y x → B x ⊕ W)
    (key : Labels x → ℤ),
    Represents x K f leg (locY x) ∧ Exterior.Price key ∧
      ∀ i, labels x n L i ∈ greedy F (family K f leg) key

theorem GreedySet.ready (h : GreedySet x n L) (pos : 0 < limit x)
    (p : 0 < n) (r : n ≤ width x) : Ready x n L := by
  obtain ⟨W,hw,d,K,f,leg,key,v,price,greed⟩ := h
  let := hw
  let := d
  obtain ⟨J,hj,e⟩ := family_bound K f leg price
  have bound : (pack x n L).d ≤ 4*width x := by
    have a := total_bound (n := n) (N := (even x).pairs) (J := J) (L := L)
      (fun i t => e _ (greed ⟨i,t⟩))
    have c := (collect_valid (even x).pairs true L n).size
    unfold Sparse.total at a
    change (collect (even x).pairs true L n).1.1 ≤ _
    unfold width at *
    omega
  have g := numbering pos n L
  have z := g.duration greed price
  have t := (pack x n L).square_le
  have a := width_pos x
  refine ⟨p,r,g.valid v greed p,z.trans ?_,?_⟩
  · apply Nat.add_le_add
    · change rows x + 2*((pack x n L).d+1) ≤ _
      unfold rows width at *
      omega
    · unfold Compare.allowance
      change 2*((Nat.log 2 (pack x n L).d+1)*_+n) ≤ _
      gcongr
  · unfold cap
    omega

variable [DecidableEq F]

def bundle (x : Input F) (n : ℕ) (L : Mem Ids) (a : Mem ℕ) :=
  (pack x n L).emit a

theorem bundle_realized [Fintype W] [DecidableEq W]
    {K : Matrix (B x) W F} {f : B x ⊕ W → F} {leg : Y x → B x ⊕ W}
    {z : B x ⊕ W → ℕ} {a : Mem ℕ} {key : Labels x → ℤ}
    (v : Represents x K f leg (locY x)) (t : Numbers x leg z a)
    (greed : ∀ i, labels x n L i ∈ greedy F (family K f leg) key)
    (pos : 0 < limit x) (i : Fin n) :
    ∃ c : F, c ≠ 0 ∧ (fun k => bundle x n L a i.val (z k+1)) =
      c • wanted K f leg (labels x n L i) :=
  (numbering pos n L).realized i v t greed (Nat.zero_lt_of_lt i.isLt)

end NR15.Tier.Builder
