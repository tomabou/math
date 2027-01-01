import FastLDMI.Global.Marked.Exchange

/-! # Executing a bounded search and the associated update on a positive result -/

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

variable [DecidableEq K] {c : Controller T I K} {x x' : Packet T I K}
  {k j l p z : ℕ} {w : MM.Kernels} {s : Ask T I K}

def ask (x : Packet T I K) (b : ℕ × ℕ) := do
  let u ← Pulse.fst x
  let p ← Pulse.snd x
  let C ← Pulse.snd p
  let f ← Pulse.ref u.snap
  let X ← Pulse.ref f.tree
  let l ← Pulse.ref u.active
  let r ← Pulse.join l b
  let s ← Pulse.join C r
  Pulse.join X s

def respond (c : Controller T I K) (α : I → ℤ) (x : Packet T I K) (p : Answer T I) :=
  Pulse.cases p
    (fun _ => Pulse.join x 0)
    (fun z => do
      let t ← Pulse.fst z
      let u ← Pulse.snd z
      let d ← Pulse.fst u
      let g ← Pulse.snd u
      let y ← exchange c α x t d
      Pulse.join y g)

def attempt (c : Controller T I K) (α : I → ℤ) :
    Task (Packet T I K × ℕ × ℕ) (Packet T I K × ℕ) :=
  fun x y t =>
    let r := ask x.1 x.2
    ∃ p j, c.side.locate r.val p j ∧ y = (respond c α x.1 p).val ∧
      t = r.time + 1 + j + 1 + (respond c α x.1 p).time

theorem attempt_det (h : c.side.locate.Deterministic) (α : I → ℤ) :
    Task.Deterministic (attempt c α) := by
  rintro x y y' a b ⟨p,j,r,rfl,rfl⟩ ⟨q,k,s,rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := h r s
  exact ⟨rfl,rfl⟩

theorem miss {b : ℕ × ℕ}
    (h : c.side.locate (ask x b).val none k) :
    attempt c α (x,b) (x,0) (38+k) := by
  refine ⟨none,k,h,rfl,?_⟩
  simp only [ask,respond,Pulse.cases,Pulse.bind_time,Pulse.join,Pulse.ref_time,Pulse.fst,Pulse.snd]
  omega

theorem hit {b : ℕ × ℕ}
    (h : c.side.locate (ask x b).val (some (t,d,g)) k) :
    let r := exchange c α x t d
    attempt c α (x,b) (r.val,g) (51+k+r.time) := by
  refine ⟨some (t,d,g),k,h,rfl,?_⟩
  simp only [ask,respond,Pulse.cases,Pulse.bind_time,Pulse.join,Pulse.ref_time,Pulse.fst,Pulse.snd]
  omega

end
end FastLDMI.Global.Marked
