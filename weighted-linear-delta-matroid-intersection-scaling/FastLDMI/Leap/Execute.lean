import FastLDMI.Leap.Charge

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap.Code
open Arbor Polar Motion Isle Stability Rise Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

variable {D : Store V K} {g : V → K} {X Y : Matrix V V K}
  {r : Report V K} {k : ℤ}

theorem execute (v : Axis V) (a : Gate e C P Q D h g M) (z : Scene Q C x X)
    (b : Beam C x.q p f) (n : ℕ) :
    Runs v Q C h x X p f n (go v C h Q.mate n x p f) := by
  obtain ⟨q,L,l,t⟩ := a.branch
  have i : h ∈ C := t.center
  induction n generalizing x X p f with
  | zero =>
    have w := go_zero v C h Q.mate x p f
    rw [Nat.cast_zero]
    refine ⟨⟨X,?_⟩,?_⟩
    · rw [w.1]; exact .nil z b
    rw [w.1,w.2]; exact paid_zero .. 
  | succ n ih =>
    by_cases r : Ready C x p f h
    · have w := go_hit v Q.mate n z i r
      have m := high a.amend a.old t z r
      have s : (0:ℤ) < (n.succ:ℤ) := by omega
      refine ⟨⟨basis C x h f n.succ X,?_⟩,?_⟩
      · rw [w.1]
        exact .endRun z b m s
      rw [w.1]
      exact paid_hit v z m s w.2
    have w := go_miss v Q.mate n i r
    let j := Grove.Code.run v C h Q.mate x p f
    obtain ⟨d,m⟩ := Grove.Code.update z b v h
    let y := go v C h Q.mate n j.val.store (p+1) j.val.signal
    have e₀ := d.pass.beam
    have next := ih d.pass.scene e₀
    have s : Meter.Shift C x j.val.store 1 := by
      change Meter.Shift C x (Grove.Code.run v C h Q.mate x p f).val.store 1
      rw [d.eqn]; exact (Meter.shift_clean z d.found).mono (subset_univ _)
    obtain ⟨N,t₀⟩ := next.log
    refine ⟨⟨N,?_⟩,?_⟩
    · rw [w.1,Nat.cast_succ,add_comm]
      exact .tick z b d (fun g => delay z b v g i r) t₀
    rw [w.1,Nat.cast_succ,add_comm]
    exact paid_tick m next.charge w.2 s

def run (v : Axis V) (C : Finset V) (h : V) (m : V → V) (l : ℤ)
    (x : Store V K) (p : ℤ) (f : V → K) := do
  let n ← Pulse.toNat l
  go v C h m n x p f

theorem paid (v : Axis V) (a : Gate e C P Q D h g M) (z : Scene Q C x X)
    (b : Beam C x.q p f) (s : 0 ≤ l) :
    let t := run v C h Q.mate l x p f
    (∃ Y, Trace Q C h x X p f l t.val Y) ∧
    (t.time:ℤ) ≤ 19+260000*((v.len:ℤ)+1)^2*t.val.log.length ∧
    ∀ A B, (t.time:ℤ) ≤ 19+260000*allowance A v.len B C x l t.val := by
  have w := execute v a z b l.toNat
  rw [Int.toNat_of_nonneg s] at w
  simp only [run,bind_val,bind_time,toNat_val]
  have := toNat_le l
  refine ⟨w.log,?_,fun A B => ?_⟩
  · have := w.charge.1; omega
  have := w.charge.2 A B; omega


end
end FastLDMI.Leap.Code
