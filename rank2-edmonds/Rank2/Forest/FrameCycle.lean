import Rank2.Forest.FrameBits
import Rank2.Forest.Retain

/-! One step of a sequence of updates. The current untransformed
matrix is also maintained. A fresh inverse-height estimate at each
step refers only to this untransformed matrix. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame.Program
open Code Run

abbrev Live (I J : Type) := Both (Mat I J) (State I J)

variable {I J K : Type} [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq J]
    [Fintype I] [Online.Address I] [Online.Address J] [Fintype J] {A : Wire} {x : A K} {g : Gauge K} {h w : ℕ}
    {M : Matrix I J K} {F : Data I J K}
    {W : Matrix I Unit K} {U : Matrix Unit J K}
    {a : Bank A I Unit} {u : Bank A Unit J}

def live (M : Matrix I J K) (F : Data I J K) : Live I J K := (M,state F)

def heldInput (A : Wire) (I J : Type) [Fintype I] [Fintype J] :
    Input (Both A (Live I J)) I J :=
  Input.read (.seq .snd .snd)

def unscaled (A : Wire) (I J : Type) [Fintype I] [Fintype J] :
    Bank (Both A (Live I J)) I J := Code.get (.seq .snd .fst)

def level (n j h : ℕ) := h + normalH (n+j) h + 2

def cycleH (n j h : ℕ) :=
  let d := level n j h
  max (updateH n d) (d+(d+d+2)+3)

def cycleW (n j : ℕ) := 40100*(n+1)*(n+j+2)

omit [DecidableEq J] in
theorem live_ok (hv : Valid M F) (hm : Small g h M) (hh : 2 ≤ h) (x : A K) :
    Ready g (heldInput A I J) (x,live M F) F 4 (level (Fintype.card I) (Fintype.card J) h) ∧
    Delivers g (unscaled A I J) (x,live M F) M 4 (level (Fintype.card I) (Fintype.card J) h) := by
  have hb := normal_height hv hm hh (Nat.le_add_right _ (Fintype.card J))
    (Nat.le_add_left (Fintype.card J) _)
  have hu := hb.mono (show normalH _ h ≤ level (Fintype.card I) (Fintype.card J) h
    by unfold level; omega)
  exact ⟨⟨Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ hu.1,
    Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ hu.2⟩,
    Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩
      (hm.mono (by unfold level; omega))⟩

def cycle (L : Labels I J) (a : Bank A I Unit) (u : Bank A Unit J) :
    Flow (Both A (Live I J)) (fun _ : Labels I J => Live I J) :=
  let m := unscaled A I J
  let l := Bank.pull (.fst (B := Live I J)) a
  let r := Bank.pull (.fst (B := Live I J)) u
  (pulse m (heldInput A I J) L l r).retain.bind fun L' =>
    .send L' (.pair (.seq .fst (.matrix (Bank.add m (Bank.outer l r)))) .snd)

def Succeeds (L : Labels I J) (M : Matrix I J K) (b : ℕ)
    (L' : Labels I J) (y : Live I J K) :=
  ∃ G, Valid M G ∧ Full G ∧ Changes L G.labels b ∧ L' = G.labels ∧ y = live M G

theorem cycled (hv : Valid M F) (hf : Full F) (hm : Small g h M) (hh : 2 ≤ h)
    (ha : Delivers g a x W 4 h) (hu : Delivers g u x U 4 h) :
    Arrives g (cycle F.labels a u) (x,live M F) (Succeeds F.labels (M+W*U) 3)
      (cycleW (Fintype.card I) (Fintype.card J)) (cycleH (Fintype.card I) (Fintype.card J) h) := by
  let n := Fintype.card I
  let j := Fintype.card J
  let d := level n j h
  obtain ⟨hr,hD⟩ := live_ok hv hm hh x
  have ht : h ≤ d := by unfold d level; omega
  have hl := (ha.before (live M F)).weaken le_rfl ht
  have hh' := (hu.before (live M F)).weaken le_rfl ht
  have hp := pulsed hv hf hr hD hl hh' (hh.trans ht)
  have hm' := (hD.add (hl.outer hh')).pack
  unfold cycle
  refine (hp.retain.bind (v := matCost n j 14) (b := d+(d+d+2)+3) ?_).weaken ?_ le_rfl
  · rintro _ ⟨_,_⟩ ⟨rfl,G,hg,hG,hc,rfl,rfl⟩
    refine Arrives.send ?_ ⟨G,hg,hG,hc,rfl,rfl⟩
    have ht₁ : Meets ((Code.fst (A := Both A (Live I J)) (B := State I J)).run
        (height g) ((x,live M F),state G)) (x,live M F) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    exact (pair_meets (seq_meets ht₁ hm')
      (show Meets ((Code.snd (A := Both A (Live I J)) (B := State I J)).run
        (height g) ((x,live M F),state G)) (state G) 0 0 from ⟨rfl,le_rfl,le_rfl⟩)).weaken
      (by rw [Nat.zero_add,Nat.add_zero]) (by unfold d n j; omega)
  · unfold matCost n j pulseW cycleW
    ring_nf
    omega

end Rank2.Forest.Frame.Program
