import Rank2.UniformExtension.Load

/-! One executable initialization for every input size and field.
The special case only constructs the selected tower. Its degree is
bounded by twice the binary digit length of the requested alphabet. -/
set_option autoImplicit false
namespace Rank2.UniformExtension
open UniformMM

variable {d n p : ℕ} {K : Type} [Field K] [DecidableEq K]

def Covers (z : Cells d n K) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] (f : K →+* L),
    ∃ (s : Extension.Spectrum (Fin n) K L) (x : Fin n → Fin d → L),
      Extension.Ground s f ∧ (∀ i, Function.Injective (x i)) ∧
      ∀ i a, s.See i (graph (z.get a)) (x i a)

def prepare (p d : ℕ) [Fact p.Prime] (hp : p ≤ d) (z : Vector K d) :
    Meter (Cells d (width d) K) :=
  let r := built p d
  let n := widthRun d
  let t := populate (n:=n.val) r.val (small_entries hp) z
  ⟨t.val,r.work+t.work+n.work+32⟩

def setupTime (d : ℕ) :=
  construction d + populateTime d (width d) + 64*(d+1) + 32

theorem prepared [Fact p.Prime] [CharP K p] (hp : p ≤ d) :
    let r := prepare p d hp (detect K d).val.saved
    Covers r.val ∧ r.work ≤ setupTime d := by
  obtain ⟨hz,ht⟩ := populate_ok (K:=K) (built p d).val (small_entries hp)
  refine ⟨?_,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (built_bound hp) ht) (widthRun_work d)) _⟩
  intro L _ _ f
  obtain ⟨s,x,hg,hx,hs⟩ := (built_symbols (p:=p) d).2 K L f
  refine ⟨s,x,hg,hx,?_⟩
  intro i a
  dsimp only [prepare]
  rw [hz]
  exact hs i a

inductive Start (K : Type) (d : ℕ)
  | basic (z : Vector K d)
  | tower (z : Cells d (width d) K)

def launch (K : Type) [Field K] [DecidableEq K] (d : ℕ) : Meter (Start K d) :=
  let r := detect K d
  if h : r.val.small = 0 then ⟨.basic r.val.saved,r.work+8⟩
  else
    let _ : Fact r.val.small.Prime := ⟨(small_char h).2.1⟩
    let t := prepare r.val.small d (small_char h).1.le r.val.saved
    ⟨.tower t.val,r.work+t.work+8⟩

def Start.Valid : Start K d → Prop
  | .basic z => Function.Injective z.get
  | .tower z => Covers z

theorem launched (K : Type) [Field K] [DecidableEq K] (d : ℕ) :
    (launch K d).val.Valid ∧ (launch K d).work ≤ 16+28*d+setupTime d := by
  unfold launch
  dsimp only
  split
  · next h =>
    refine ⟨large_char h,?_⟩
    dsimp only
    rw [detect_cost]
    omega
  next h =>
  obtain ⟨hp,hp',hc⟩ := small_char h
  let _ : Fact (detect K d).val.small.Prime := ⟨hp'⟩
  obtain ⟨hv,hw⟩ := prepared (K:=K) hp.le
  refine ⟨hv,?_⟩
  dsimp only
  rw [detect_cost]
  omega

def launchTime (d : ℕ) := 22000*(d+1)*Extension.logarithm d^3

theorem startup (K : Type) [Field K] [DecidableEq K] (d : ℕ) :
    (launch K d).work ≤ launchTime d := by
  refine (launched K d).2.trans ?_
  have hi : width d ≤ 2*Extension.logarithm d := (stages_ok d).2
  have ht : populateTime d (width d) ≤ populateTime d (2*Extension.logarithm d) := by
    unfold populateTime insertTime Extension.cellW Code.matCost
    gcongr
  unfold setupTime
  apply (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left ht _) _) _) _).trans
  unfold populateTime insertTime Extension.cellW Code.matCost launchTime construction
    Extension.logarithm
  ring_nf
  omega

theorem rational (d : ℕ) :
    (launch ℚ d).val = Start.basic (detect ℚ d).val.saved := by
  have h : (detect ℚ d).val.small = 0 := by simp [detect_small,ringChar.eq_zero]
  simp [launch,h]

end Rank2.UniformExtension
