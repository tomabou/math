import Rank2.UniformForest.Extract
import Rank2.UniformForest.Replay

/-! An exact online implementation of the full BFS route, including
the dependent control label. No pre-certified answer, old graph
closure, or equality oracle is passed to the executable procedure. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Rank2.UniformForest.Scan
open Forest.Bfs Forest.Bfs.Device Online
variable {A : Wire} {m d j : ℕ}
open Run
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}
    {I : Type} {F : Forest.Atlas m I} {P : Forest.Plan F} {hp : P.Legal}
    {f : Frames m} {x : Vector (Cell m) m}

open UniformDense (fillW)

private theorem price {m t r s : ℕ} (hm : m ≤ t)
    (hr : r ≤ (1024*t+(400*m+144))*rate t)
    (hs : s ≤ fillW m (rate t+4+20)+4+(fillW m (rate t+4+20)+4+6)) :
    r + 1024*(m+1) + s + 8 ≤ (2048*t+256)*rate t := by
  have hg := rate_large t
  generalize rate t = q at *
  unfold fillW at *
  nlinarith [Nat.mul_le_mul_left q hm]

theorem admission_ok (x : Vector (Cell m) m) (h : K → ℕ) :
    let z := fun i => x.get i
    let t := run z h
    Read z (admission h x).val ∧ (admission h x).peak = t.peak ∧
    (admission h x).work + 8 ≤ (2048*t.work+256)*rate t.work := by
  let z := fun i => x.get i
  obtain ⟨hp,hw,he⟩ := charges x h
  change Rep (K:=ℚ) (run z h).work (Summary m) _ (run z h).val at he
  rw [answers] at he
  have hx := extraction he
  refine ⟨hx.val,?_,price (lower z h) hw hx.work⟩
  simp only [admission,hp,Nat.eq_zero_of_le_zero hx.peak,Nat.max_zero]

theorem admission_same (x : Vector (Cell m) m) (h g : K → ℕ) :
    Same (admission h x) (admission g x) := by
  have he := (solve UnitW x).same h g ()
  simp only [admission,extract,Same,he.1,he.2,and_self]

@[macro_inline] def route (A : Wire) (x : Vector (Cell m) m)
    (hx : (fun i => x.get i) = sheet hp) :
    FF' (Device.route (A:=A) hp) (unpacked hp) 2048 256 where
  run h a :=
    let r := admission h x
    let t : Valid hp := ⟨r.val,hx ▸ (admission_ok x h).1⟩
    ⟨some ⟨t,a⟩,r.work+8,r.peak⟩
  ok := by
    intro K _ _ N h a b ha
    obtain ⟨hf,he,hw⟩ := admission_ok x h
    rw [hx] at hf he hw
    obtain ⟨w,hl,ht⟩ := observed h b hf
    refine .send (z:=⟨_,hf⟩) (w:=w) rfl ?_ (ha.mono (Nat.le_add_right ..)) ?_
    · rw [← he] at ht
      exact ht
    · exact hw.trans (Nat.mul_le_mul
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _)
        (rate_mono (hl.trans (Nat.le_add_left ..))))
  same := by
    intro K _ _ h g a
    have hs := admission_same x h g
    refine ⟨?_,congrArg (·+8) hs.2⟩
    exact congrArg some (congrArg (fun v : Valid hp => (⟨v,a⟩ : (_ : Valid hp) × Storage A K))
      (Subtype.ext hs.1))

end Rank2.UniformForest.Scan
