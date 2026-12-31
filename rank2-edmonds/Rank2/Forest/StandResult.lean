import Rank2.Forest.Renovate

/-! Reading a collection of updated frames without copying its
entries. Heights refer to the newly normalized matrix alone. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space.Renovate
open Matrix Code Run Internal Charge
open Rank2.Forest.Frame
open scoped Classical

variable {m p h : ℕ} {I T K : Type} {Y Z : Memory m p} [Field K] [DecidableEq K]
    [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    {e : I → Line m} {q : T → Line m} {r : Renovate Y Z e q}
    {V : Matrix (I ⊕ T) (Line m) K} {A A' : Wire} {l : Stands A Y e}
    {g : Gauge K} {v : Storage Z (Sum.elim e q)} {x : v.wire K}

def Outcome (r : Renovate Y Z e q) (l : Stands A Y e)
    (V : Matrix (I ⊕ T) (Line m) K) (j : Z.nodes) :
    Names Z (Sum.elim e q) j → Bundle Z (Sum.elim e q) j K → Prop :=
  Padding.Achieved (Stands.readAt l (r.source j)).labels
    (supplement (Space.block (Z.forest.set j)) (Sum.elim e q) V) (steps T Y Z)

def New (r : Renovate Y Z e q) (l : Stands A Y e) (l' : Stands A' Z (Sum.elim e q)) :=
  ∀ j, (Frame.columns (l' j).labels \
    Frame.columns (Stands.readAt l (r.source j)).labels).card ≤ 3*steps T Y Z

def limit (m h : ℕ) := h + Program.normalH (2*m) h

theorem raised (m h : ℕ) : h ≤ limit m h := Nat.le_add_right ..

theorem activated (hv : Stored g (Outcome r l V) v x)
    (hs : Small g h V) (hh : 2 ≤ h)
    (hi : Fintype.card (I ⊕ T) ≤ 2*m) :
    Staged g (load v) x V (limit m h) ∧ New r l (load v) := by
  have hp : Fintype.card (Line m) ≤ 2*m := by simp [Line,mul_comm]
  constructor
  · intro j
    obtain ⟨y,hy,G,hG,hf,hc,hl,rfl⟩ := hv j (by simp)
    have hj : Fintype.card (Slots (Z.forest.set j) (Sum.elim e q)) ≤ 2*m :=
      (inside_bound _ _).trans hi
    have hM : Small g h (supplement (Space.block (Z.forest.set j)) (Sum.elim e q) V) := by
      intro i j
      simp only [supplement,Matrix.submatrix_apply,cut_apply]
      split
      · exact (height_zero _).trans hh
      · exact hs _ _
    have hB := (Program.normal_height hG hM hh hj hp).mono
      (show Program.normalH (2*m) h ≤ limit m h from Nat.le_add_left ..)
    refine ⟨G,hl.symm,hG,hf,?_⟩
    have he : Meets ((Code.seq (v.get j (by simp)).2 .snd).run (height g) x)
        (Program.state G) 0 0 :=
      seq_meets hy ⟨rfl,le_rfl,le_rfl⟩
    exact ⟨Delivers.read (w := 0) (seq_meets he ⟨rfl,le_rfl,Nat.zero_le _⟩) hB.1,
      Delivers.read (w := 0) (seq_meets he ⟨rfl,le_rfl,Nat.zero_le _⟩) hB.2⟩
  · intro j
    obtain ⟨y,hy,G,hG,hf,hc,hl,_⟩ := hv j (by simp)
    rw [show (load v j).labels = G.labels from hl]
    exact hc

end Rank2.Forest.Space.Renovate
