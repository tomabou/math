import FastLDMI.Global.Marked.Watch

/-! # Physical pivot and marked repricing from a search result -/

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

variable [DecidableEq K] {c : Controller T I K} {x x' : Band T I K}
  {k j l p z : ℕ} {w : MM.Kernels} {s : Ask T I K} {τ₁ : ℕ} {C : Cargo T I K}

def positivePivot (c : Controller T I K) (α : I → ℤ) (x : Band T I K)
    (t : Finset T) (d : Finset I) := do
  let p ← Pulse.snd x
  let A ← Pulse.snd p
  let L ← pivot c.axes c.kernel A t d
  let f ← Pulse.ref (move c.positive L t d)
  let o ← Pulse.ref (change c.terminals c.pairs L t d)
  execute c.axes c.pairs α f o x

def exchange (c : Controller T I K) (α : I → ℤ) (x : Packet T I K)
    (t : Finset T) (d : Finset I) := do
  let r ← openBand x
  let e ← Pulse.snd x
  let C ← Pulse.snd e
  let y ← positivePivot c α r t d
  let U ← readTree y
  let k ← c.side.next U t d C
  attach y k

theorem exchange_run {x : Packet T I K} {z : Band T I K}
    (e : (positivePivot c α x.band t d).val = z) :
    let r := c.side.next z.1.snap.tree t d x.2.2
    let p := positivePivot c α x.band t d
    let a := exchange c α x t d
    a.val = (z.1,z.2,r.val) ∧ a.time = 44+p.time+r.time := by
  have v : (openBand x).val = x.band := rfl
  constructor
  · simp only [exchange,Pulse.bind_val,v,e]
    rfl
  simp only [exchange,Pulse.bind_time,v,e]
  change 13+1+(2+1+(2+1+(_+1+(6+1+((c.side.next z.1.snap.tree t d x.2.2).time+1+15))))) = _
  omega

private theorem bill {x y w a u₀ u₁ v₀ v₁ : ℕ} (p₀ : j ≤ fee) (b : l ≤ fee)
    (g : a ≤ fee) (big : 500 ≤ fee) (p : 2 ≤ M)
    (q : x ≤ j*M) (v : y ≤ fee+k) (t : k+u₁ ≤ u₀+l*M) (u : w+v₁ ≤ v₀+a*M) :
    44+(2+1+(2+1+(x+1+(1+1+(1+1+y)))))+w+(u₁+v₁) ≤ u₀+v₀+4*fee*M := by
  rw [Nat.mul_assoc 4]
  have := Nat.mul_le_mul_right M p₀
  have := Nat.mul_le_mul_right M b
  have := Nat.mul_le_mul_right M g
  have := Nat.mul_le_mul_left fee p
  omega

theorem Budget.exchange (h : Budget c data N R τ τ₁ fee) (r : Ready data.M R A α B D y X L)
    (cache : c.side.resident y.chart X C)
    (seen : Chart.Seen y.marks y.origin) (strict : ∀ e, y.chart.tight ∅ e → e = ∅)
    (tight : y.chart.tight t d) (sat : y.chart.saturated t d) (pos : 0 < t.card) :
    let a := Marked.exchange c α (ship y X L C) t d
    ∃ A' Y J C', y.chart.Step t d A' ∧
      a.val = ship (y.markedPivot A' t d) Y J C' ∧
      c.side.resident (y.markedPivot A' t d).chart Y C' ∧
      Ready data.M R A α B D (y.markedPivot A' t d) Y J ∧ Global.Shift data.M X Y 0 ∧
      a.time + funds c.side data.M R (τ+τ₁) Y C' ≤ funds c.side data.M R (τ+τ₁) X C + 4*fee*(data.M+t.card+d.card) := by
  obtain ⟨j,q,w⟩ := h.pivot
  obtain ⟨step,p⟩ := w r.prepared.alt tight
  obtain ⟨l,z,u⟩ := h.changes
  obtain ⟨Z,H,J,a,b,f⟩ := u.exchange r.prepared seen strict step sat pos
  have ready := r.exchange seen step a b f
  let R' := (Marked.pivot c.axes c.kernel y.chart.mat t d).val
  have v := execute_val c.axes c.pairs (move c.positive R' t d) r.valid
    (change_val c.terminals c.pairs R' t d y) X (table y.chart L)
  have m := h.exchange_time r.valid X (table y.chart L) R' t d
  dsimp only [request,move,R'] at v m
  rw [f.matrix] at v
  have big : 500 ≤ fee := by have := h.positive; have := h.enough; omega
  have ne : 2 ≤ data.M+t.card+d.card := by have := data.large; omega
  obtain ⟨l',small,x⟩ := h.search
  have update := x.next r.prepared cache strict step sat ready.prepared
  have run := exchange_run (c:=c) (α:=α) (x:=ship y X L C) (t:=t) (d:=d) v
  refine ⟨_,_,J,_,step,run.1,update.1,ready,f.shift,?_⟩
  rw [run.2,fund_split,fund_split]
  exact bill q z small big ne p m f.elapsed update.2

end
end FastLDMI.Global.Marked
