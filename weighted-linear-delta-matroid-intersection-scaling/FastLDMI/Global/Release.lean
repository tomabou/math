import FastLDMI.Global.Prepare

/-! # Clearing a period while preserving the selected per-component bounds -/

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

variable {t m : ℕ} {cpu : Machine t m I K} {dsk : Runtime (Fin t) I K (Fin m)}
  {cell : State t m I K} {node : Frame t m I K}

open Numeric.Machine

variable [DecidableEq K]

namespace Covered
variable {k : Prices} (w : Covered cpu v k)
    {A₀ : Mat (Axes (Fin t) I) K} {b : I → ℤ}

include w

omit w in
theorem release_eq (s : Labeled T I K W) (p : Driver T I K W)
    (h : Numeric.Valid s.raw.seed s.raw.digits B s.label)
    (a : Mounted s.raw.seed s.raw.digits y x) (g : Clean x.snap) (u : s.label.Open false y) :
    tag p s.label (cleared s.raw x) .release = y :=
  inferred_clean (A:=s.raw.seed) (B:=B) (post:=s.label.Open false)
    (cleared s.raw x) s.label a g u fun _ j => (h.open_cache j).1

omit w in
theorem all_clipped (q : Upper p s) (M : ℕ) :
    Tier.Normal M .empty All s.raw.mem.snap.tree :=
  Lower.transport q.normal (fun _ _ => rfl) (fun _ _ => rfl)
    (.inr (Nat.lt_succ_self _))

theorem license_release {x z} :
    (engine cpu).Normal x A₀ b → (cache cpu v).active z x → (cache cpu v).height x ≤ (engine cpu).peak →
    ∃ out p, (engine cpu).call x .release out p ∧
    (engine cpu).views.ok x.tree out ∧ ((engine cpu).face x).Open false ((engine cpu).views.face out) ∧
    (cache cpu v).clear ⟨x.tree,out⟩ ∧ (∀ P, (cache cpu v).picked x P → (cache cpu v).picked ⟨x.tree,out⟩ P) ∧
      (cache cpu v).height ⟨x.tree,out⟩ ≤ (cache cpu v).height x ∧ p ≤ (cache cpu v).reserve z x + unitCost cpu v k*(engine cpu).n := by
  intro g c _
  obtain ⟨s,h⟩ := engine_good g.toGood
  have now : Active cpu v z x.raw := c
  cases v₀ : z.high with
  | true =>
    have on := now.high v₀
    let r := cleared x.raw.raw x.raw.raw.mem
    have run : command cpu x.tree x.raw.raw .release r (3+(2+15)) := by
      apply decode_some now.phase
      exact branch_true v₀ (committed r)
    have eq := release_eq x.raw cpu h s.mounted on.clean (.inl rfl)
    have sv : Stored x.tree ⟨r,x.raw.label⟩ := ⟨s.mounted,s.signs,s.ground⟩
    have cl : Clear cpu.data.M (⟨r,x.raw.label⟩ : State t m I K) :=
      ⟨rfl,on.clean,all_clipped on _⟩
    exact ⟨_,_,graph x run eq,sv,.inl rfl,cl,fun _ => id,le_rfl,
      ((by decide : 16+(3+(2+15)) ≤ 128).trans (w.quick w.pos)).trans (Nat.le_add_left ..)⟩
  | false =>
    have on := now.low v₀
    have p := Lower.release_ordinary (w.low x.tree x.raw.raw.grid)
      s.actual h on.active s.ground.located
    rw [← s.mounted.1] at p
    generalize q : cpu.cfg.full x.raw.raw.digits false x.raw.raw.mem = m₀ at p
    obtain ⟨y,mt,u,_,n,_,_,loc,e,pay⟩ := p
    obtain ⟨h',live,_⟩ := h.open_cache u
    let r := cleared x.raw.raw m₀.val
    have run : command cpu x.tree x.raw.raw .release r (3+(2+(m₀.time+1+15))) := by
      apply decode_some now.phase
      apply branch_false v₀
      rw [q]
      exact chain_of (Action.eval m₀) (committed r)
    have eq := release_eq x.raw cpu h mt e u
    have sv : Stored x.tree ⟨r,y⟩ := ⟨mt,h'.signs,stays s.ground.grid live.subset,loc⟩
    have cl : Clear cpu.data.M (⟨r,y⟩ : State t m I K) := ⟨rfl,e,n _⟩
    refine ⟨_,_,graph x run eq,sv,u,cl,?_,?_,?_⟩
    · intro P f
      change picked cpu.data.M x.tree x.raw.raw.grid y.chart.live P
      rw [live]
      exact f
    · change pressure cpu.data.M y.chart.live m₀.val.snap.tree ≤ _
      rw [live,pressure_low on.small]
      exact Nat.zero_le _
    have cost := w.low_payment (j:=m₀.time) (e:=0) w.pos pay
    simp only [cache,reserve,v₀,Bool.false_eq_true,if_false]
    exact (by omega : 16+(3+(2+(m₀.time+1+15))) ≤ 128+m₀.time+0).trans cost

end Covered

end
end FastLDMI.Global
