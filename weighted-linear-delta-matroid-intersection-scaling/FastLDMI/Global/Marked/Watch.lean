import FastLDMI.Global.Marked.Controller

/-! # Repeated observation and fresh auxiliary installation -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}



variable [DecidableEq K] {c : Controller T I K} {τ₁ : ℕ} {C : Cargo T I K}

def installAt (s : Side T I K) (x : Band T I K) := do
  let e ← Pulse.snd x
  let A ← Pulse.snd e
  let U ← readTree x
  let C ← s.install U A
  attach x C

def watchProgram (c : Controller T I K) (α : I → ℤ) (x : Packet T I K) := do
  let r ← openBand x
  let y ← execute c.axes c.pairs α c.positive.watch (watch c.pairs) r
  installAt c.side y

def watchOp (c : Controller T I K) (α : I → ℤ) : Task (Packet T I K) (Packet T I K) :=
  fun x p t =>
    let r := watchProgram c α x
    p = r.val ∧ t = r.time

theorem watchDet (c : Controller T I K) (α : I → ℤ) :
    Task.Deterministic (watchOp c α) :=
  fun a b => ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩

theorem watch_run (c : Controller T I K) (α : I → ℤ)
    {x : Packet T I K} {z : Band T I K}
    (e : (execute c.axes c.pairs α c.positive.watch (watch c.pairs) x.band).val = z) :
    let r := c.side.install z.1.snap.tree z.2.2
    let p := execute c.axes c.pairs α c.positive.watch (watch c.pairs) x.band
    watchOp c α x (z.1,z.2,r.val) (44+p.time+r.time) := by
  have y : (openBand x).val = x.band := rfl
  constructor
  · simp only [watchProgram,Pulse.bind_val,y,e]
    rfl
  simp only [watchProgram,Pulse.bind_time,y,e]
  change _ = 13+1+(_+1+(2+1+(2+1+(6+1+((c.side.install z.1.snap.tree z.2.2).time+1+15)))))
  omega

private theorem watch_bill {k l j a b c₀ c₁ u₀ u₁ v₀ v₁ : ℕ} (p : k ≤ fee) (q : l ≤ fee)
    (h : 500*N ≤ fee) (n : 0 < N)
    (x : a ≤ fee+j) (t : j+u₁ ≤ u₀+k*N) (e : v₁ ≤ v₀) (f : b+c₁ ≤ l*N) :
    44+a+b+(u₁+(v₁+c₁)) ≤ u₀+(v₀+c₀) + 4*fee*N := by
  have m := Nat.le_mul_of_pos_right fee n
  have := Nat.mul_le_mul_right N p
  have := Nat.mul_le_mul_right N q
  rw [Nat.mul_assoc 4]
  omega

theorem Budget.watch (h : Budget c data N R τ τ₁ fee) (v : Numeric.Valid A α B y)
    (z : Base B D y X) (m : FullTable y X G) (b : Bounded data.M R X)
    (f : 128*data.M < y.chart.live.card) (r : ∀ i, (y.marks i).seen = none)
    (C : Cargo T I K) :
    ∃ p j, watchOp c α (packet y X G C) p j ∧
      High.Output data.M B D X (y.watch univ) p.band ∧
      c.side.resident (y.watch univ).chart p.1.snap.tree p.2.2 ∧
      j + funds c.side data.M R (τ+τ₁) p.1.snap.tree p.2.2 ≤
        funds c.side data.M R (τ+τ₁) X C + 4*fee*N := by
  obtain ⟨L,a,e⟩ := m
  change G = table y.chart L at e
  subst G
  have o := Ready.intro v z b a
  obtain ⟨k,q,u⟩ := h.changes
  obtain ⟨l,i₀,x⟩ := h.search
  obtain ⟨J,i,w⟩ := u.watch o.prepared f r
  have j := o.watch i w
  have install := x.install j.prepared (o.strict r)
  have d := execute_val c.axes c.pairs c.positive.watch v (watch_val c.pairs r) X (table y.chart L)
  have t := h.watch_time α v r X (table y.chart L)
  dsimp only [request] at d t
  rw [w.matrix] at d
  refine ⟨_,_,watch_run c α (x:=ship y X L C) d,j.output w.shift (o.strict r),install.1,?_⟩
  rw [fund_split,fund_split]
  exact watch_bill q i₀ h.enough h.positive t w.elapsed (shift_safe w.shift R τ₁) install.2

end
end FastLDMI.Global.Marked
