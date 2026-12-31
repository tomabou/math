import Rank2.Internal.ForkScan

/-! A single pass through the candidates produces an inclusion-maximal
row. Each comparison scans one row, so there is no sorting step. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Panel
open Cut Frag

variable {m d w h b : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {X : D K} {W : Cells m K} {V : Set (Fin m)} {z : Fin d → K}
    {P : Code D (Data d m)} {i j a v : Fin m} {u : Bool}
    {r : SiteAddr D m} {l : List (Fin m)}

def Best (W : Cells m K) (V : Set (Fin m)) (v : Fin m) (l : List (Fin m)) (a : Fin m) :=
  a ∈ side W V v true ∧ ∀ i ∈ l, i ∈ side W V v true →
    below W V v a ⊆ below W V v i → below W V v i ⊆ below W V v a

def Better (W : Cells m K) (V : Set (Fin m)) (v a i : Fin m) :=
  i ∈ side W V v true ∧ below W V v a ⊆ below W V v i

omit [DecidableEq K] in
theorem Best.change (h : Best W V v l a) (hi : Better W V v a i) :
    Best W V v (i::l) i := by
  refine ⟨hi.1,?_⟩
  intro j hj he ht
  rcases List.mem_cons.mp hj with rfl|hj
  · exact Set.Subset.rfl
  · exact Set.Subset.trans (h.2 j hj he (Set.Subset.trans hi.2 ht)) hi.2

omit [DecidableEq K] in
theorem Best.same (h : Best W V v l a) (hi : ¬ Better W V v a i) :
    Best W V v (i::l) a := by
  refine ⟨h.1,?_⟩
  intro j hj he ht
  rcases List.mem_cons.mp hj with rfl|hj
  · exact (hi ⟨he,ht⟩).elim
  · exact h.2 j hj he ht

def cell (P : Code D (Data d m)) (r : SiteAddr D m) (i : Fin m) :=
  Reads.check (reader P) (.inl true) r (.addr i) r (.addr i)
def belowF (P : Code D (Data d m)) (r : SiteAddr D m) (i : Fin m) :=
  both (member P false i) (cell P r i)
def improve (P : Code D (Data d m)) (r : SiteAddr D m) (i : Fin m) :=
  both (member P true i) (every fun j =>
    either (opposite (belowF P r j)) (belowF P (.addr i) j))

def improveW (m : ℕ) := fee+4+(m*(time+2)+1+2)

namespace View
variable (hv : View g b h P X z V v W)
include hv

theorem cell_ok (hr : At g r X a) (i : Fin m) :
    Tests g (cell P r i) X (Color W true a i) fee (Reads.high h) :=
  Reads.color hv.reads hr (at_const ..) true

theorem below_ok (hr : At g r X a) (i : Fin m) :
    Tests g (belowF P r i) X (i ∈ below W V v a) (fee+4+(fee+2)) (Reads.high h) :=
  ((hv.member_ok false i).both (hv.cell_ok hr i)).weaken le_rfl (by simp)

theorem improve_ok (hr : At g r X a) (i : Fin m) :
    Tests g (improve P r i) X (Better W V v a i) (improveW m) (peak h) := by
  have hh := Tests.every (fun j : Fin m =>
    (((hv.below_ok hr j).opposite.either
      (hv.below_ok (at_const g X i) j)).iff
        (show j ∉ below W V v a ∨ j ∈ below W V v i ↔
          (j ∈ below W V v a → j ∈ below W V v i) by tauto)).weaken
      (by unfold time; omega : _ ≤ time) (by unfold peak; omega : _ ≤ peak h))
  rw [Fintype.card_fin] at hh
  exact (((hv.member_ok true i).both hh).iff
    ⟨fun he => ⟨he.1,fun _ => he.2 _⟩,fun he => ⟨he.1,fun _ hi => he.2 hi⟩⟩).weaken
    le_rfl (by unfold peak; omega)

end View

def best (d : ℕ) (o : Fin m) : List (Fin m) → Code (Data d m) (AddrV m)
  | [] => seek (member .arg true) .addr (.addr o)
  | i::l => .keep (best d o l) (.cond (improve .fst .snd i) (.addr i) .snd)

def bestW (m n : ℕ) := m*(fee+4+1)+1 + n*(improveW m+2)

theorem best_ok (hv : View g b h .arg (data z V v W) z V v W)
    (ha : Anchor W V v) (o : Fin m) (l : List (Fin m)) :
    Yields g (best d o l) (data z V v W) (Best W V v l) (bestW m l.length) (peak h) := by
  induction l with
  | nil =>
    have hh := Yields.seek (q := fun i : Fin m => .addr i) (r := .addr o)
      (R := Best W V v []) (w' := 1) (hv.member_ok true)
      (fun i hi => ⟨i,(Cost.addr ..).weaken le_rfl (Nat.zero_le _),hi,by simp⟩)
      (fun hn => by obtain ⟨i,hi⟩ := ha.nonempty true; exact (hn i hi).elim)
    rw [Fintype.card_fin] at hh
    exact hh.weaken (by simp [bestW]) (le_max_right ..)
  | cons i l ih =>
    obtain ⟨a,hc,hb⟩ := ih
    have hg : View g b h (Code.fst : Code (Both (Data d m) (AddrV m)) _)
        (data z V v W,a) z V v W := ⟨Peek.fst ..,hv.alphabet,hv.low⟩
    have ht := (Peek.snd (A := Data d m) (B := AddrV m) g (data z V v W) a).cost
      (h := 0) trivial
    have hh := hg.improve_ok (ht.weaken (by decide : 0 ≤ 16) le_rfl) i
    have hf := Yields.cond (R := Best W V v (i::l)) (q := .addr i) (r := .snd) (w' := 1)
      (h' := 0) hh (fun he => ⟨_,Cost.addr ..,hb.change he⟩)
      (fun he => ⟨_,ht.weaken (by decide) le_rfl,hb.same he⟩)
    rw [best]
    exact (Yields.keep hc hf).weaken (by unfold bestW; rw [List.length_cons,Nat.succ_mul]; omega)
      (by omega)

def maximal (d : ℕ) (o : Fin m) := best d o (List.finRange m)

theorem maximal_ok (hv : View g b h .arg (data z V v W) z V v W)
    (ha : Anchor W V v) (o : Fin m) :
    Yields g (maximal d o) (data z V v W) (MaxRow W V v) (bestW m m) (peak h) := by
  have hh := best_ok hv ha o (List.finRange m)
  rw [List.length_finRange] at hh
  exact hh.imp (fun a he => ⟨he.1,fun i => he.2 i (by simp)⟩)

end Rank2.Internal.Star.Panel
