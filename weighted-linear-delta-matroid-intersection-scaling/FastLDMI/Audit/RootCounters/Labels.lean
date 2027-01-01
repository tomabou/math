import FastLDMI.Audit.RootCounters.Tally
import FastLDMI.Audit.RootCounters.Qualify
import FastLDMI.Global.Concrete.Form

/-! Physical arguments to the root test. The tally computed before
the mask pass and the operand of each invocation are the same slots. -/

namespace FastLDMI.RootCounters
open Steps.Arithmetic LDMI Global Platter.Concrete
noncomputable section

variable {V K : Type} [DecidableEq V]
    {d : Settings V K} {g : ℕ}

theorem post_time {A : Type} (x : Calc A) :
    (post x).time = (enter x).record.length := by
  change 1+x.record.length = x.record.length+1
  rw [Nat.add_comm]

theorem post_same {A : Type} (x : Calc A) : Same (enter x) (post x) :=
  ⟨rfl,(post_time x).symm⟩

def rows (v : Axis V) (l : List V) (m : V → V) :=
  next (zeros v) fun z => crawl m z l

theorem rows_ok (v : Axis V) (l : List V) (m : V → V) :
    post (rows v l m) = Slate.number v l m := by
  apply realize
  unfold rows Slate.number
  rw [entered]
  exact joined (zeros_ok v) (fun _ => crawl_ok ..)

theorem rows_cost (v : Axis V) (m : V → V) :
    (post (rows v v.indices m)).time = 8+v.len*26 := tally_size v m

def high (d : Settings V K) (g : ℕ) (m : V → V) (b : V → ℕ) (i : V) := do
  let j ← Pulse.read m i
  let q ← Pulse.equal d.axis j i
  let t ← Pulse.read b i
  let p ← post (choice d.ties d.N g t)
  let r ← Pulse.neg p
  Pulse.both q r

theorem high_eq (d : Settings V K) (g : ℕ) (m : V → V) (b : V → ℕ) (i : V) :
    high d g m b i = Platter.Concrete.highTest d g m b i := by
  simp only [high,Platter.Concrete.highTest,qualify_eq]

theorem high_time (d : Settings V K) (g : ℕ) (m : V → V) (b : V → ℕ) (i : V) :
    (high d g m b i).time = 365 := by
  have a (x) : (Pulse.neg x).time = 3 := by simp [Pulse.neg,Pulse.test_time]
  have c (x y) : (Pulse.both x y).time = 3 := by simp [Pulse.both,Pulse.test_time]
  simp only [high,Pulse.bind_time,a,c,Pulse.read,Pulse.equal,post_time,operations]

def flags (d : Settings V K) (g : ℕ) (m : V → V) := do
  let l ← Pulse.ref d.axis.indices
  let b ← post (rows d.axis l m)
  Pulse.mask d.axis (high d g m b)

theorem flags_eq (d : Settings V K) (g : ℕ) (m : V → V) :
    flags d g m = Platter.Concrete.labels d g m := by
  have z (b) : high d g m b = Platter.Concrete.highTest d g m b := funext (high_eq d g m b)
  simp only [flags,Platter.Concrete.labels,rows_ok,z]

/-- Initialization, all increments, then every row test including
the rows whose parent differs. -/
theorem flags_time (d : Settings V K) (g : ℕ) (m : V → V) :
    (Platter.Concrete.labels d g m).time = 15 + d.axis.len*395 := by
  have a (b) : (Pulse.mask d.axis (high d g m b)).time = 4+d.axis.len*369 := by
    change 4+Scan.Machine.Code.visits (fun i => (high d g m b i).time) d.axis.indices = _
    simp only [high_time,iter_cost]
    rfl
  rw [← flags_eq]
  simp only [flags,Pulse.bind_time,Pulse.ref_time,Pulse.ref_val,rows_cost,a]
  omega

def Checked (d : Settings V K) (g : ℕ) (m : V → V) :=
  Within d.N (enter (tally d.axis m)).record ∧
  ∀ i, let b := (Slate.number d.axis d.axis.indices m).val i
       let a := enter (choice d.ties d.N g b)
       b ≤ d.N ∧ Within (cap d.N) a.record ∧ a.record.length = 345 ∧
         Same a (Platter.qualify d.ties d.N g b)

theorem checked (p : 0 < d.N) (h : d.axis.len ≤ d.N) (t : g ≤ 4*d.N) (m : V → V) :
    Checked d g m := by
  have e := tally_safe d.axis m h
  refine ⟨e.1,?_⟩
  intro i
  rw [← tally_eq]
  dsimp only
  refine ⟨e.2 i,in_range _ p t (e.2 i),operations ..,?_⟩
  rw [← qualify_eq]
  exact post_same _

end
end FastLDMI.RootCounters
