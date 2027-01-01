import FastLDMI.Global.Load

/-! # Installing the charged forest from a materialized seed -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff

namespace FastLDMI.Global

open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral

noncomputable section

variable {T I K W : Type} [Field K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Face T I K} {f f' : Tier.Install.Snapshot T I K}
    {U U' : Store (Axes T I) K} {x x' : Memory T I K}
    {D D' : MatrixD (Axes T I) W}
    {N M u γ κ R d ρ τ fee : ℕ}

variable {s s' : Labeled T I K W} {p : Driver T I K W} {v : Vouchers} {z : Zone}
  {r r' : Runtime T I K W} {q : Request T W} {P : Finset W} {a : W → ℕ}
  {δ : T → ℤ} {G : Square T I K}

open Action Pulse

open Numeric.Entry

variable [DecidableEq W] [DecidableEq K]
  {S : Initial T W I K} {l : ℤ} {c : I → ℤ} {F : Finset I → Prop} {g : ℤ}

def boot (a : Axis W) (cfg : Panel.Solver T I K) (i : T)
    (q : Initial T W I K × ℤ × (I → ℤ)) := do
  let S ← Pulse.fst q
  let pay ← Pulse.snd q
  let l ← Pulse.fst pay
  let c ← Pulse.snd pay
  let A ← ref S.mat
  let p ← ref S.prices
  let input ← Pulse.join (Matrix.of A) p
  let U ← Pulse.eval (Mount.Program.build K cfg.both) input
  let D ← Spans.grid a cfg.both S i
  let x ← fillMemory cfg.left cfg.right S l U
  let b ← decodeDigits cfg.right l c
  commit (Runtime.mk A b D x none none none)

def baseMemory (l : ℤ) (c : I → ℤ) (S : Initial T W I K) :=
  display (S.face l c) (Panel.ordinary (S.face l c) (Mount.start S))

def blankState (a : Axis W) (cfg : Panel.Solver T I K) (i : T) (S : Initial T W I K)
    (l : ℤ) (α : I → ℤ) : Labeled T I K W :=
  let c := Scaling.marked α (fun _ => l)
  ⟨⟨S.mat,α,(Spans.grid a cfg.both S i).val,baseMemory l c S,none,none,none⟩,S.face l c⟩

theorem boot_val (a : Axis W) (cfg : Panel.Solver T I K) (i : T) (S : Initial T W I K)
    (l : ℤ) (α : I → ℤ) :
    (boot a cfg i (S,l,Scaling.marked α (fun _ => l))).val =
      (blankState a cfg i S l α).raw := by
  simp only [boot,bind_val,Pulse.fst,Pulse.snd,ref_val,Pulse.join,decodeDigits_val,
    fillMemory_val (c:=Scaling.marked α (fun _ => l))]
  rfl

theorem boot_le (a : Axis W) (cfg : Panel.Solver T I K) (i : T) (S : Initial T W I K)
    (l : ℤ) (c : I → ℤ) (n : 0 < N) (p : a.len ≤ 2*N) (t : cfg.both.len+1 ≤ N) :
    (boot a cfg i (S,l,c)).time ≤ 2000*N^2 := by
  have u := Pulse.eval_le (Mount.Program.build K cfg.both) (Matrix.of S.mat,S.prices)
  have h := (Spans.grid_le a cfg.both S i).trans (Spans.cost_le n p (by omega))
  have b := fillMemory_le cfg.left cfg.right S l (Mount.start S)
  have d := decodeDigits_le cfg.right l c
  have x : (cfg.both.len+1)^2 ≤ N^2 := Nat.pow_le_pow_left t 2
  have y : cfg.both.len = cfg.left.len + (cfg.right.len+cfg.right.len) := by
    simp [Axis.length_eq,Axes]
  have z := Nat.le_self_pow (by decide : 2 ≠ 0) N
  change 3+(3+(3+(3+(2+(2+(5+((Pulse.eval (Mount.Program.build K cfg.both)
    (Matrix.of S.mat,S.prices)).time+1+
      ((Spans.grid a cfg.both S i).time+1+
        ((fillMemory cfg.left cfg.right S l (Mount.start S)).time+1+
          ((decodeDigits cfg.right l c).time+1+15)))))))))) ≤ _
  omega

theorem zero_level (S : Initial T W I K) (M : ℕ) : level M (Mount.start S) = 0 := by
  refine Nat.eq_zero_of_le_zero (level_le ?_)
  intro i _
  apply (Meter.rank_cap ..).trans
  rw [Meter.height]
  rcases i with _|(_|_) <;> exact le_rfl

theorem initial_clip (S : Initial T W I K) (M : ℕ) :
    Tier.Normal M .empty All (Mount.start S) := by
  rintro (i|i|i) _
  · exact .point
  · exact .pair
  · exact .pair

theorem seed_anchor (h : S.Cert F c g) (l : ℤ) : Panel.Anchor S.mat (S.face l c) := by
  refine ⟨h.alt,?_⟩
  change Pivot S.mat (axes (univ \ (univ : Finset T)) (∅ : Finset I)) S.mat
  rw [show univ \ (univ : Finset T) = ∅ by simp,axes_empty]
  exact Pivot.nil _

theorem seed_ordinary (h : S.Cert F c g) (l : ℤ) : Ordinary (S.face l c) (Mount.start S) :=
  ⟨⟨_,Mount.Cert.forest h l⟩,(Mount.Cert.setUp h l).price⟩

theorem seed_ground (h : S.Cert F c g) (l : ℤ) (a : Axis W) (v : Axis (Axes T I)) (i : T) :
    Ground S.tree (Spans.grid a v S i).val (S.face l c) (Mount.start S) := by
  refine ⟨Spans.grid_frame a v h.shape i _,?_⟩
  change Placed (sites (twice S.tree) _) (fare _) _
  rw [Spans.grid_sites a v h.shape i]
  exact Mount.Cert.placed h

theorem seed_stored (a : Axis W) (cfg : Panel.Solver T I K) (i : T)
    (h : S.Cert F (Scaling.marked α fun _ => l) g) (ok : ∃ s, F s) :
    Stored S.tree (blankState a cfg i S l α) := by
  have u := h.valid ok α l rfl
  have t := Panel.start (seed_anchor h l) u (seed_ordinary h l)
  exact ⟨⟨rfl,t⟩,u.signs,seed_ground h l a _ i⟩

theorem seed_clear (a : Axis W) (cfg : Panel.Solver T I K) (i : T) (S : Initial T W I K)
    (l : ℤ) (α : I → ℤ) :
    Clear M (blankState a cfg i S l α) :=
  ⟨rfl,fun _ _ => rfl,initial_clip S _⟩

theorem seed_zero (a : Axis W) (cfg : Panel.Solver T I K) (i : T) (S : Initial T W I K)
    (l : ℤ) (α : I → ℤ) :
    height M (blankState a cfg i S l α) = 0 := by
  change pressure M _ (Mount.start S) = 0
  simp [pressure,zero_level]

end
end FastLDMI.Global
