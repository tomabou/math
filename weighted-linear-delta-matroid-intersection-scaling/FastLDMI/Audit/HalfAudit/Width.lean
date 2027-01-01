import FastLDMI.Audit.HalfAudit.Exact
import FastLDMI.Window.Ruler.Task

/-! # Exact division of the common width

Reached endpoints are either twice the trial limit or a certified gap
at a single vertex. The rule is valid for every intermediate trial of
the doubling search, as well as the final returned width. -/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 450000
set_option maxRecDepth 3400

open Matrix Finset LDMI Sum
namespace FastLDMI.HalfAudit
open Polar Arbor Motion Gliding
open MM (Result)
open Arms.Dag (steps)
open Distance Numeric Numeric.Dispatch Gliding.Ferry
noncomputable section

variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [DecidableEq W] [Field K] {A : Mat (Axes T I) K} {α : I → ℤ}
    {B : Tree T W} {D : MatrixD (Axes T I) W}
    {P : Tier.Book (Axes T I) K} {L : Polar.Change (Axes T I) K}
    {x : Store (Axes T I) K} {F : Finset W}
    {X : Matrix (Axes T I) (Axes T I) K} {l θ : ℤ} {k n N : ℕ}
    {β : MM.Bank} {ε γ : ℝ} {y₀ : Numeric.Face T I K}
    {order : List W} {f : Tier.Install.Snapshot T I K} {z₀ : Zone}
    {data : LDMI.Check.Data T I} {h : ℤ → Result ℤ}


theorem endpoint_exact (e : Exact h) (a : Numeric.Valid A α B y₀)
    (p : Endpoint B y₀.chart F (2*(k : ℤ)) l) :
    h l = ⟨l/2,1⟩ := by
  apply e.even p.nonneg
  have m := p.bound
  by_cases u : l = 2*(k:ℤ)
  · omega
  obtain ⟨i,_,g⟩ := p.event (by omega)
  have := Ruler.parity a g
  omega

variable [DecidableEq K] {v : Axis (Axes T I)} {t₀ : Axis T} {w : Axis W} {i₀ : Axis I}

/-- The invocation and conversion are the original Ruler.attempt.
Its halving instruction now has only an exact-division contract. -/
def attempt (h : ℤ → Result ℤ) (t₀ : Axis T) (w : Axis W) (v : Axis (Axes T I))
    (β : MM.Bank) (B : Tree T W) (f : Tier.Install.Snapshot T I K)
    (t : Finset T) (F : Finset W) (k : ℕ) :=
  let a := Ferry.launch t₀ w v β B f t F (2*k)
  let j := h a.value.1
  (⟨j.value.toNat,a.cost+(steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.mul,.read,.mul,.write]+j.cost)⟩ : Result ℕ)

theorem attempt_exact (e : Exact h) (t₀ : Axis T) (w : Axis W) (v : Axis (Axes T I))
    (a : Flight.Fleet β ε γ) (p : v.len ≤ N)
    (u : Guide A α B y₀ D f P L n θ)
    (b : B.Legal (duration F k)) (c : (2:ℤ)*k ≤ θ) :
    attempt h t₀ w v β B f y₀.chart.live F k =
      Ruler.attempt t₀ w v β B f y₀.chart.live F k := by
  have ok : (twice B).Legal (duration F (2*(k:ℤ)).toNat) := by
    rw [show (2*(k:ℤ)).toNat = 2*k by omega,← double_duration]
    exact twice_legal b
  obtain ⟨g,_⟩ := Ferry.service t₀ w v u a p ok (by omega) c
  have r := endpoint_exact e u.valid (Ferry.endpoint u ok g)
  simp only [attempt,Ruler.attempt,r]
  rfl

theorem seek_exact {ask ask' : ℕ → Result ℕ} {k i : ℕ} (m fuel : ℕ)
    (pk : 0 < k) (pi : 0 < i)
    (e : ∀ j, 0 < j → j ≤ k → ask' j = ask j) :
    Ruler.seek ask' k m fuel i = Ruler.seek ask k m fuel i := by
  induction fuel generalizing i with
  | zero => simp only [Ruler.seek,e k pk le_rfl]
  | succ r ih =>
    rw [Ruler.seek,Ruler.seek]
    by_cases s : k ≤ i ∨ m+1 ≤ i
    · simp only [s,if_true,e k pk le_rfl]
    simp only [s,if_false,e i pi (by omega),ih (i:=i+i) (by omega)]
def common (h : ℤ → Result ℤ) (w : Axis W) (i₀ : Axis I) (t₀ : Axis T) (v : Axis (Axes T I))
    (β : MM.Bank) (B : Tree T W) (f : Tier.Install.Snapshot T I K)
    (t : Finset T) (α : I → ℤ) (p : I → Scaling.Mark) (δ : T → ℤ)
    (F : Finset W) (q : W → Option ℕ) :=
  let k := Ruler.cap w i₀ t₀ F q α p δ
  let r := Ruler.seek (attempt h t₀ w v β B f t F) k.value v.len (v.len+1) 1
  let a := Ruler.broadcast w F r.value
  (⟨a.val,k.cost+r.cost+a.time+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.add,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.write,.write]⟩ :
    Result (W → ℕ))


theorem common_exact (e : Exact h) (a₀ : Flight.Fleet β ε γ)
    (dim : Ruler.Dimensions w i₀ t₀ v N)
    (all : ∀ i, i ∈ order) (a : Numeric.Valid A α B y₀)
    (g : Tier.Panel.Actual A α y₀ f)
    (c : Global.Low data.M B D y₀ z₀ f) (p : Query data B y₀ F false z₀.cap) :
    let q := B.limit z₀.cap order
    common h w i₀ t₀ v β B f y₀.chart.live α y₀.marks y₀.chart.price F q =
      Ruler.compute w i₀ t₀ v β B f y₀.chart.live α y₀.marks y₀.chart.price F q := by
  obtain ⟨w₁,w₂,w₃⟩ := Ruler.independent p
  have m := Ruler.cap_ok w i₀ t₀ all a p.ready w₁ w₂ p.proper
  obtain ⟨P,L,θ,j,y⟩ := Ruler.guide_low a g c (fun _ k => m.cap w₁ k)
  have run := seek_exact (ask':=attempt h t₀ w v β B f y₀.chart.live F)
    (ask:=Ruler.attempt t₀ w v β B f y₀.chart.live F)
    v.len (v.len+1) m.pos (show 0 < 1 by decide)
    (fun i _ le => attempt_exact e t₀ w v a₀ ((Nat.le_succ _).trans dim.len) j
      (legal_le (Ruler.legal all w₃ m.bound) (duration_le le)) (by omega))
  simp only [common,Ruler.compute,run]

def commonQuote (h : ℤ → Result ℤ) (w : Axis W) (i₀ : Axis I) (t₀ : Axis T) (v : Axis (Axes T I))
    (β : MM.Bank) (x : Ruler.Input T I K W) :=
  let c := x.1
  let z := common h w i₀ t₀ v β c.tree c.live.snap c.live.active c.digits c.live.marks
    c.live.price c.chosen x.2
  (⟨z.value,z.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.write]⟩ : Result (W → ℕ))


/-- Equality at the interface of the actual common-width service, on
each output vector and exact time, including call and return. -/
theorem common_iff (e : Exact h) (a₀ : Flight.Fleet β ε γ)
    (dim : Ruler.Dimensions w i₀ t₀ v N)
    (all : ∀ i, i ∈ order) (a : Numeric.Valid A α B y₀)
    (g : Tier.Panel.Actual A α y₀ f)
    (c : Global.Low data.M B D y₀ z₀ f) (p : Query data B y₀ F false z₀.cap)
    (out : W → ℕ) (cost : ℕ) :
    let u := (Global.scene B D (Tier.Panel.display y₀ f) α F,B.limit z₀.cap order)
    Ruler.task w i₀ t₀ v β z₀ u out cost ↔
      Stations.task (fun x => Pulse.invoke (commonQuote h w i₀ t₀ v β x)) u out cost := by
  let u := (Global.scene B D (Tier.Panel.display y₀ f) α F,B.limit z₀.cap order)
  have r : commonQuote h w i₀ t₀ v β u = Ruler.quoteAll w i₀ t₀ v β u := by
    have r₀ := common_exact e a₀ dim all a g c p
    exact congrArg (fun j : Result (W → ℕ) => (⟨j.value,j.cost+39⟩ : Result (W → ℕ))) r₀
  change _ ↔ ((Pulse.invoke (commonQuote h w i₀ t₀ v β u)).val = out ∧
    (Pulse.invoke (commonQuote h w i₀ t₀ v β u)).time = cost)
  rw [r]
  rfl

end
end FastLDMI.HalfAudit
