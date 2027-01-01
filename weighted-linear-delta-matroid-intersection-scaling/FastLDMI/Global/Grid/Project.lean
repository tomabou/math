import FastLDMI.Global.Grid.Build

/-! # A paid shortest-distance update for every row -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Global.Sweep
open Numeric Numeric.Entry Distance Arbor Pulse Spans
noncomputable section

variable {T W V : Type} [DecidableEq W] {B : Numeric.Tree T W}
    {e f u v w r x y : W} {s t : W → Bool}
    {l : List (W × W × W)} {d a b : W → ℕ}
    {D : MatrixD V W} {N : ℕ}

def start (a : Axis W) (d δ : W → ℕ) :=
  tab a fun i => do
    let x ← Pulse.read d i
    let y ← Pulse.read δ i
    minus x y

theorem start_time (a : Axis W) (d δ : W → ℕ) :
    (start a d δ).time ≤ 4+a.len*17 :=
  tab_le (n:=13) a (fun _ => le_rfl)

def row (a : Axis W) (B : Numeric.Tree T W) (δ : W → ℕ)
    (D : MatrixD V W) (l : List (W × W × W)) (i : V) := do
  let d ← Pulse.read D i
  let s ← start a d δ
  bothWays B δ l s

theorem row_time (a : Axis W) (B : Numeric.Tree T W) (δ : W → ℕ) (D : MatrixD V W)
    (h : l.length ≤ a.len) (i : V) :
    (row a B δ D l i).time ≤ 12+a.len*117 := by
  have x := start_time a (D i) δ
  have y := bothWays_cost B δ l (start a (D i) δ).val
  simp only [row,bind_time,bind_val,Pulse.read]
  omega

theorem row_ok (a : Axis W) (D : MatrixD V W) (δ : W → ℕ) (i : V)
    (p : Trail B s l) (g : ∀ i ∈ B.verts, s i = true)
    (h : B.Shape) (z : B.Legal δ) (t : Distance.Label B (D i)) :
    ∀ j ∈ B.verts, (row a B δ D l i).val j = project B δ (D i) j := by
  have k := p.floor (b:=(start a (D i) δ).val) (t.projected h z)
    (fun _ c => project_direct _ _ c)
  intro j b
  obtain ⟨u,v,e⟩ := project_eq δ (D i) j (B:=B) ⟨j,b⟩
  refine le_antisymm ?_ (k j b)
  rw [e]
  exact p.upper δ (start a (D i) δ).val u j (g _ v) (g _ b)

def run (a : Axis W) (v : Axis V) (B : Numeric.Tree T W) (r : W)
    (δ : W → ℕ) (D : MatrixD V W) := do
  let z ← build a B r
  let l ← Pulse.snd z
  tab v (row a B δ D l)

theorem run_time (a : Axis W) (v : Axis V) (δ : W → ℕ) (D : MatrixD V W)
    (h : B.Shape) (p : r ∈ B.verts) (n : 0 < N) (u : a.len ≤ 2*N) (f : v.len ≤ N) :
    (run a v B r δ D).time ≤ 1000*N^2 := by
  have j := build_le a B r
  have y := tab_le v (row_time a B δ D (build_ok a h p).2.2)
  rw [show 12+a.len*117+4 = 16+a.len*117 by omega] at y
  have b : 30+a.len*7+a.len*(87+a.len*56) ≤ 30+(2*N)*7+(2*N)*(87+(2*N)*56) := by
    gcongr
  have c : 4+v.len*(16+a.len*117) ≤ 4+N*(16+2*N*117) := by
    gcongr
  simp only [run,bind_time,bind_val,Pulse.snd]
  have := Nat.le_self_pow (by decide : 2 ≠ 0) N
  nlinarith [j.trans b,y.trans c]

theorem run_ok (a : Axis W) (v : Axis V) (δ : W → ℕ) (D : MatrixD V W)
    (h : B.Shape) (p : r ∈ B.verts) (z : B.Legal δ)
    (t : ∀ i, Distance.Label B (D i)) :
    ∀ i j, j ∈ B.verts → (run a v B r δ D).val i j = shift B δ D i j := by
  obtain ⟨e,q,_⟩ := build_ok a h p
  exact fun i => row_ok a D δ i e q h z (t i)

end
end FastLDMI.Global.Sweep
