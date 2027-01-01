import FastLDMI.DTree.Issue
import FastLDMI.DTree.Emit

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service
open MM Arms.Dag
namespace Root
variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {M : Polar.Change (Axes T I) K}
    {k m : ℕ} {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}

variable {x : Ends T} {X : Traverse.State (Axes T I) K}
    {q : Processor K} {d N : ℕ} {R : ℝ} {exec : Inquiry (Axes T I) K}
    {φ : Axes T I → ℕ} {u : Registry (name u₀.m)}

/-! # Exact tariff of one terminal decision and projection -/

def tariff (R : ℝ) (d n : ℕ) : Tariff :=
  fun j a b => ⌈R⌉₊ * (allowance d n j a b + 4000000000*(n+1)^2)

private theorem meter_aux {n i l a b y : ℕ} (u : 1 ≤ R)
    (p : i ≤ 3000000000*(n+1)^2+8) (t : l ≤ 140*(n+1)^2)
    (x : a ≤ b) (f : (y:ℝ) ≤ R * ((a+1100*(n+1)^2:ℕ):ℝ)) :
    i+y+l+39+84*(n+1)^2+2 ≤ ⌈R⌉₊ * (b+4000000000*(n+1)^2) := by
  have h : 1 ≤ ⌈R⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (zero_lt_one.trans_le u)).ne'
  have n₀ : 0 < (n+1)^2 := by positivity
  have w : y ≤ ⌈R⌉₊ * (a+1100*(n+1)^2) := by
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_mul]
    exact f.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have c : i+l+39+84*(n+1)^2+2 ≤ ⌈R⌉₊*(3000001000*(n+1)^2) :=
    (show i+l+39+84*(n+1)^2+2 ≤ 3000001000*(n+1)^2 by omega).trans (Nat.le_mul_of_pos_left _ h)
  rw [show i+y+l+39+84*(n+1)^2+2 = y+(i+l+39+84*(n+1)^2+2) from by omega]
  refine (Nat.add_le_add w c).trans ?_
  rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)

variable [DecidableEq K] {want : Bool}

def project (q : Processor K) (a : Axis T) (r : Axis (Axes T I))
    (want : Bool) (U : Finset T) (u : Store (Axes T I) K)
    (X : Traverse.State (Axes T I) K) (j : Stream.Report (Axes T I) K r.len)
    (B : Matrix (Axes T I) (Axes T I) K) : Result (Finset T × Finset (Fin r.len)) :=
  let x := issue a r want U u
  let y := send q (Index.ofAxis r) u x.value X B j.events
  let z := emit a j.axis x.value y.value
  ⟨z.value,x.cost+y.cost+z.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.jump,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,
    .read,.read,.read,.read,.read,.jump,.read,.read,.write]⟩

def Due (want : Bool) (U : Finset T) (Y : Bin (Axes T I) K)
    (u₀ : Store (Axes T I) K) (z : Route.Locus policy J) (σ : Axes T I ≃ Fin m)
    (y : Finset T × Finset (Fin m)) :=
  Selects want U Y u₀ z σ y.1 y.2 ∧ Informs z σ k (Sectional.pull σ y.2)

omit [DecidableEq K] in
theorem due {s : Seat A c U p w P u₀.toBed M} {D : Finset (Axes T I)}
    (v : Requested s want x) (t : Ticket z σ u₀ Y x D) :
    Due want U Y u₀ z σ (chosen x,result σ x D) :=
  ⟨⟨v.inside,v.pair,fun n => ⟨by rw [v.absent n]; rfl,t.2.1 (v.absent n)⟩,t.1⟩,t.2.2⟩

set_option maxHeartbeats 500000 in
theorem project_ok (eng : Engine K q N d R) (a : Axis T)
    (r : Axis (Axes T I)) (n : r.len ≤ N) (s : Seat A c U p w P u₀.toBed M)
    (ok : want = true → Success s)
    (j : Stream.Report (Axes T I) K r.len) {b e l c' : ℕ}
    (out : Stream.Output r policy u₀ Y b e X j l c')
    (z : Route.Locus policy j.events)
    (c : z.contact = Route.roots (z.stage 0))
    (top : z.stage j.tape.length = beginFrom u₀ Y) :
    let y := project q a r want U u₀ (z.stage 0) j z.contact
    Due want U Y u₀ z j.axis y.value ∧
      y.cost+84*(r.len+1)^2+2 ≤ tariff R d r.len y.value.2.card (b-l) (e-c') := by
  obtain ⟨v,t⟩ := issue_ok a r s ok
  obtain ⟨l₀,l₁,l₂⟩ := dimensions out
  obtain ⟨p,f⟩ := send_ok s eng (r.length_eq.symm.le.trans n)
    v.permitted top l₀ (Index.ofAxis r) j.axis c
  let x := (issue a r want U u₀).value
  let y := send q (Index.ofAxis r) u₀ x (z.stage 0) z.contact j.events
  obtain ⟨a₀,a₁⟩ := emit_ok a j.axis x y.value
  rw [← r.length_eq] at f
  have a₂ := allowance_mono (M:=d) (n:=r.len) (size_result j.axis x y.value) l₁ l₂.le
  change Ticket z j.axis u₀ Y x y.value at p
  dsimp only [project]
  change Due _ _ _ _ _ _ (emit _ _ x y.value).value ∧ _
  rw [a₀]
  exact ⟨due v p,meter_aux eng.large t a₁ a₂ f⟩

end Root

end
end FastLDMI.DTree
