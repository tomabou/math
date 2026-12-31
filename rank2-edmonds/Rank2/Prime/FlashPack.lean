import Rank2.Prime.FlashRun

/-! Compiling and selecting a numerical displacement from the alphabet. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

namespace Numeric.Flash
open Frag
variable {K : Type} [Field K] [DecidableEq K] {d m w h : ℕ} {g : Gauge K}
    {z : Fin d → K} {W : Cells m K} {k i j : Fin m} {a b t : K}


/-- Keep the fixed coefficient trees folded while checking the cost
of a larger routine. The equation is a field of the implementation. -/
opaque compiled : {v : Test → Code Data (Point 8) // ∀ r, v r = (test r).vector 8} :=
  ⟨fun r => (test r).vector 8,fun _ => rfl⟩

def vector (r : Test) := compiled.val r

theorem vector_eq (r : Test) : vector r = (test r).vector 8 := compiled.property r

def vectorW := Finset.univ.sup fun r => cap (vector r)
def fee := 128 + vectorW
def high (h : ℕ) := max (Atomic.roof 128 h) (Atomic.roof vectorW (Atomic.roof 128 h))
def sample (i j : Fin m) (r : Test) : Code (Focus m) (Point 8) := .seq (pick i j) (vector r)

private theorem entryCost (u : Test → Code Data (Point 8))
    (hl : Low g h (Focus m) (W,k,a,b)) (i j : Fin m) (r : Test) :
    let w := Finset.univ.sup fun x => cap (u x)
    Cost g ((pick i j).seq (u r)) (W,k,a,b) (val (u r) (data (trio W k i j) a b))
      (128+w) (max (Atomic.roof 128 h) (Atomic.roof w (Atomic.roof 128 h))) := by
  have hw := Finset.le_sup (f := fun x => cap (u x)) (Finset.mem_univ r)
  exact ((pick_ok b hl i j).fixed (u r)).weaken (Nat.add_le_add_left hw _)
    (max_le_max le_rfl (Nat.mul_le_mul_right _ hw))

theorem sample_ok (hl : Low g h (Focus m) (W,k,a,b)) (i j : Fin m) (r : Test) :
    Cost g (sample i j r) (W,k,a,b) (val (vector r) (data (trio W k i j) a b))
      fee (high h) :=
  entryCost vector hl i j r

abbrev Grid (m : ℕ) := Fin m × Fin m × Test
def count (m : ℕ) := m*(m*5)
def idx (m : ℕ) : Fin (count m) ≃ Grid m :=
  (Online.Numbered.code (I:=Grid m)).symm
abbrev Choice (d m : ℕ) := Fast.Avoid d (count m) 7
abbrev Entry (d m : ℕ) := Both (Point d) (Focus m)

def pack (m : ℕ) : Code (Focus m) (Table (Fin (count m)) (Point 8)) :=
  .tab fun t => sample (idx m t).1 (idx m t).2.1 (idx m t).2.2

def choose (q : Choice d m) : Code (Entry d m) Scalar :=
  .seq (.pair .fst (.seq .snd (pack m))) q

def chooseW (m w : ℕ) := count m * (fee+2) + w
def prepH (h : ℕ) := max h (high h)
def chooseH (m h : ℕ) (P : Polynomial ℕ) :=
  max (prepH h) (P.eval (h+count m+high h))

variable {q : Choice d m} {P : Polynomial ℕ}

theorem choose_ok (hl : Low g h (Focus m) (W,k,a,b)) (ha : Stage.Alphabet g h z)
    (hq : Fast.Avoids q w P) :
    ∃ t, Alive W k a b t ∧ height g t ≤ h ∧
      Cost g (choose q) (z,W,k,a,b) t (chooseW m w) (chooseH m h P) := by
  unfold choose pack
  generalize idx m = number
  let L : Fin (count m) → Fin 8 → K := fun t =>
    val (vector (number t).2.2) (data (trio W k (number t).1 (number t).2.1) a b)
  have ht := Cost.table (v := L) (p := fun t => sample (number t).1 (number t).2.1 (number t).2.2)
    (fun t => sample_ok hl ..)
  rw [Fintype.card_fin] at ht
  obtain ⟨t,hm,⟨i,hi⟩,hv⟩ := hq K g h (high h) z L ha ht.low
  have hb : height g t ≤ h := by rw [←hi]; exact ha.2 _
  have he : Cost g q (z,L) t w (chooseH m h P) :=
    ⟨hm.weaken le_rfl (le_max_right ..),hb.trans ((le_max_left ..).trans (le_max_left ..))⟩
  have hf := Cost.fst (B := Point d) (D := Focus m) (y := z) (g := g) (h := h) ha.2 (W,k,a,b)
  have hs := Cost.snd (A := Point d) z hl
  refine ⟨t,?_,hb,((hf.pair (hs.seq ht)).seq he).weaken
    (by simp only [chooseW,zero_add]; exact le_rfl)
    (max_le (max_le ((le_max_left ..).trans (le_max_left ..)) (le_max_left ..)) le_rfl)⟩
  intro i j r
  obtain ⟨e,he⟩ := number.surjective (i,j,r)
  have hu := hv e
  simp only [L,he,vector_eq,PowerF.vector_ok _ (deg_test r)] at hu
  exact hu

end Numeric.Flash

end Rank2.Prime


