import FastLDMI.Window.Stations.Sizes

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Numeric Distance
noncomputable section
namespace Stations
open MM (Result)
open Arms.Dag (steps)
variable {T I V W K : Type} [Fintype V] [DecidableEq V]
    [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] [DecidableEq W]
    {B : Numeric.Tree T W} {D : MatrixD V W} {u : Axis T} {v : Axis V} {w : Axis W}
    {P Q : Finset W} {l : Finset T} {i j : V} {a e : W}
    {N n d M b h κ : ℕ} {q r : W → ℕ} {f : W → Option ℕ}
open Pulse

def task {J L : Type} (p : J → Pulse L) : Scaling.Task J L := fun x y d =>
  (p x).val = y ∧ (p x).time = d

theorem deterministic {J L : Type} (p : J → Pulse L) :
    Scaling.Task.Deterministic (task p) := by
  rintro x y z s t ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

def sizes (w : Axis W) (v : Axis (Axes T I)) (u : Axis T) (M : ℕ) :=
  task fun a : Numeric.Tree T W × Global.SiteGrid T I W × Finset T => do
    let B ← fst a
    let j ← snd a
    let D ← fst j
    let l ← snd j
    assess w v u M B D l

variable {w₀ : Axis (Axes T I)} {S : Global.SiteGrid T I W}

theorem sizes_det (w : Axis W) (v : Axis (Axes T I)) (u : Axis T) (M : ℕ) :
    Scaling.Task.Deterministic (sizes w v u M) := deterministic _

theorem sizes_ok (sw : w.len ≤ 2*N) (sv : w₀.len ≤ N) (su : u.len ≤ N)
    (pos : 0 < N) (h : N ≤ M^2) (hk : 320 ≤ κ)
    (a : B.Ready l) (g : Grid (twice B) l S) :
    ∃ s, Scaling.Task.Under (sizes w w₀ u M) (B,S,l) s (κ*N*M*M) ∧
      B.Light l M s ∧
      ∀ P, B.Selection l M s .individual P → Global.picked M B S l P := by
  refine ⟨(assess w w₀ u M B S l).val,⟨_,⟨rfl,rfl⟩,?_⟩,?_⟩
  · have c := assess_cost sw sv su pos M B S l
    change 3+(3+(3+(3+(assess w w₀ u M B S l).time))) ≤ _
    have p : 1 ≤ N^2 := Nat.pow_pos pos
    apply le_trans (b:=320*N^2)
    · omega
    rw [sq,show κ*N*M*M = κ*(N*M^2) by ring]
    gcongr
  rw [assess_val]
  by_cases p : 128*M < l.card
  · rw [if_pos p]
    rw [w₀.length_eq] at sv
    exact ⟨Distance.light a.shape g.label p (sv.trans h),fun _ y _ i v =>
      ((y.individual rfl).2 _ v).2.2⟩
  rw [if_neg p]
  exact ⟨.inl (fun _ _ => Nat.zero_le M),fun _ _ q => (p q).elim⟩

end Stations

end
end FastLDMI.Gliding
