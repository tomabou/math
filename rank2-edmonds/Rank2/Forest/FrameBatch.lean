import Rank2.Forest.FrameFresh

/-! Combined dynamic frame update. The output frame already has
the target row indexing. The cardinality estimate controls the
later materialization of fresh strips. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame.Padding
open Matrix Code Run Program

variable {I J D N T K : Type} [Field K] [DecidableEq K]
    [DecidableEq I] [DecidableEq D] [DecidableEq N] [DecidableEq J]
    [Fintype I] [Online.Address N] [Online.Address J] [Online.Address T] [Fintype D] [Fintype N] [Fintype J] [Fintype T]
    {A : Wire} {g : Gauge K} {x : A K} {h : ℕ}
    {M : Matrix I J K} {F : Data I J K} {m : Bank A I J} {r : Program.Input A I J}
    {W : Matrix N T K} {U : Matrix T J K}
    {a : Bank A N T} {u : Bank A T J}

def batch (E : I ⊕ D ≃ N) (L : Labels I J) (m : Bank A I J) (r : Program.Input A I J)
    (a : Bank A N T) (u : Bank A T J) :
    Flow A (fun _ : Labels N J => Program.Live N J) :=
  .keep (prepare E m r) (series a u (Online.ordered Finset.univ) (names E L))

def batchW (n j t : ℕ) := prepareW n j + t*cycleW n j

def batchH (n j t h : ℕ) := max h (cycleH n j (radius h t))

def Achieved (L : Labels I J) (Z : Matrix N J K) (t : ℕ)
    (L' : Labels N J) (y : Program.Live N J K) :=
  ∃ G, Valid Z G ∧ Full G ∧ (columns G.labels \ columns L).card ≤ 3*t ∧
    L' = G.labels ∧ y = live Z G

theorem batched (E : I ⊕ D ≃ N) (hv : Valid M F) (hf : Full F)
    (hm : Delivers g m x M 4 h) (hr : Ready g r x F 4 h) (hh : 2 ≤ h)
    (ha : Delivers g a x W 4 h) (hu : Delivers g u x U 4 h) :
    Arrives g (batch E F.labels m r a u) x
      (Achieved F.labels (extendTo E M + W*U) (Fintype.card T))
      (batchW (Fintype.card N) (Fintype.card J) (Fintype.card T))
      (batchH (Fintype.card N) (Fintype.card J) (Fintype.card T) h) := by
  have ht := series_full (valid E hv) (full E hf) (arranged E hm hh).small hh ha hu
  refine Arrives.keep (prepared E hm hr hh) (ht.change ?_)
  rintro _ _ ⟨G,hg,hG,hc,rfl,rfl⟩
  exact ⟨G,hg,hG,fresh (E := E) (L := F.labels) hc,rfl,rfl⟩

end Rank2.Forest.Frame.Padding
