import Rank2.Internal.Selection

/-! Primitive cost of the reduction at a universal site. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Board
open Cut

variable {m d h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {a : Left m K} {C : Mid m K} {b : Right m K} {z : Fin d → K}
    {W : Cells m K} {k : Fin m}

theorem assemble_lb (h : ℕ) : h ≤ assembleH h := by
  unfold assembleH Reads.normH RootCell.peak; omega

variable (hi : Admissible g h z a C b) (hk : Whole (Rect.normal a C b) k)
include hi

def systemTable (a : Left m K) (C : Mid m K) (b : Right m K) (k : Fin m) :=
  table (Rect.normal a C b) k

def systemWeight (a : Left m K) (C : Mid m K) (b : Right m K) (k : Fin m) :=
  weight (Rect.normal a C b) k

theorem populate_ok (ht : Low g (RootCell.peak h) (TableW m) (systemTable a C b k)) :
    Cost g (populate d m) ((normalized z a C b,k),systemTable a C b k)
      (request z a C b k (systemWeight a C b k) (expand (systemTable a C b k)))
      (populateW m) (assembleH h) := by
  have hp := Peek.fst (A := Selection d m) (B := TableW m)
    g (normalized z a C b,k) (systemTable a C b k)
  have hq := Peek.snd (A := Selection d m) (B := TableW m)
    g (normalized z a C b,k) (systemTable a C b k)
  have ha := hp.left.left.cost hi.low.1
  have hc : At g (.seq .fst .snd : Code (Enlarged d m) _)
      ((normalized z a C b,k),systemTable a C b k) k :=
    (hp.right.cost (h := 0) trivial).weaken (by decide) le_rfl
  have hr := hp.left.left.right.right.left.cost hi.low.1.2.2.1
  have he := hq.cost ht
  have hm := RootCell.leaf_ok hc
  have hw := RootCell.weight_ok hc (Reads.dense_ok (hp.left.right.cost hi.low.2))
  have hu := lift_ok he
  have hv := collect_ok (Reads.norm_ok (M := expand (systemTable a C b k)) (Reads.dense_ok he) hc)
  exact (ha.pair (((hp.left.left.left.cost hi.low.1.1).pair (hm.pair (hc.pair hv))).pair
    (hw.pair (hu.pair hr)))).weaken (by unfold populateW; simp only [Nat.zero_add]; omega)
      (by unfold assembleH Reads.normH RootCell.peak; omega)

theorem assemble_ok (k : Fin m) :
    Cost g (assemble d m) (normalized z a C b,k)
      (request z a C b k (systemWeight a C b k) (expand (systemTable a C b k)))
      (assembleW m) (assembleH h) := by
  have hp := Peek.fst (A := DenseRaw d m) (B := AddrV m) g (normalized z a C b) k
  have hq := Peek.snd (A := DenseRaw d m) (B := AddrV m) g (normalized z a C b) k
  have ht := RootCell.table_ok ((hq.cost (h := 0) trivial).weaken (by decide : 0 ≤ 16) le_rfl)
    (Reads.dense_ok (hp.right.cost hi.low.2))
  exact (ht.keep (populate_ok hi ht.low)).weaken le_rfl
    (by unfold assembleH Reads.normH; omega)

include hk in
theorem assembled :
    Assembled g (assembleH h) z a C b k (systemWeight a C b k) (expand (systemTable a C b k)) := by
  have hc := center hi.pairwise hi.active (k := k) hk
  have hf := hi.pairwise.framed hi.active
  have hw := (assemble_ok hi k).low
  have hh := hc.spokes.hub
  exact ⟨⟨hi.bound.trans (assemble_lb _),⟨hi.symbols,hw.1.1⟩,hw.2.2.1,hw.2.2.2.1,hw.2.2.2.2,
    hw.2.1.2.2.2,hh,prime_of_hub hh (hc.prime hi.prime),hc.full⟩,
    hw.1.2.1,hw.1.2.2.2,⟨_,hc.portal hf rfl⟩,hc.accepted hf rfl⟩

end Rank2.Internal.Star.Board
