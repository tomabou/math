import FastLDMI.Global.Lift

/-! # Maximum consumption after the individual movement -/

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
theorem maximum_valid (h : Numeric.Valid A α B y) (u : y.Maximum y') :
    Numeric.Valid A α B y' ∧ y'.chart.live ⊆ y.chart.live := by
  obtain ⟨_,_,_,e,_,rfl⟩ := u
  exact ⟨h.pivot e,sdiff_subset⟩

theorem maximum_payment {j : ℕ}
    (e : j ≤ Tier.Maximum.budget v.exchange cpu.n cpu.cfg.threshold) :
    16+(j+1+15) ≤ unitCost cpu v k*cpu.n := by
  have b := w.rates cpu.n
  have p := w.pos
  have r : 0 < cpu.n*cpu.n := Nat.mul_pos p p
  rw [Tier.Maximum.budget,w.size,
    show 7100000*v.exchange*cpu.n^2*cpu.data.M =
      7100000*v.exchange*cpu.n*cpu.data.M*cpu.n by ring] at e
  simp only [Nat.mul_assoc] at e b
  omega

theorem license_maximum {x} :
    (engine cpu).Good x A₀ b → (cache cpu v).clear x → (cache cpu v).height x ≤ (engine cpu).peak →
    ∃ out p, (engine cpu).call x .maximum out p ∧
    (engine cpu).views.ok x.tree out ∧ ((engine cpu).face x).Maximum ((engine cpu).views.face out) ∧
    (cache cpu v).clear ⟨x.tree,out⟩ ∧ (cache cpu v).height ⟨x.tree,out⟩ ≤ (cache cpu v).height x ∧ p ≤ unitCost cpu v k*(engine cpu).n := by
  intro g c _
  obtain ⟨s,h⟩ := engine_good g
  have a : Clear cpu.data.M x.raw := c
  obtain ⟨_,_,_,_,_,r⟩ := w.fixed
  have post := Tier.Maximum.ordinary (cfg:=cpu.cfg) r s.actual h a.clean s.ground.located
  rw [← s.mounted.1] at post
  generalize hq : Tier.Maximum.run cpu.cfg x.raw.raw.digits x.raw.raw.mem = q at post
  obtain ⟨y,mount,u,_,n,_,_,loc,e,sh,pay⟩ := post
  let next := output x.raw.raw q.val
  have run : command cpu x.tree x.raw.raw .maximum next (q.time+1+15) :=
    by
      rw [command,hq]
      exact chain_of (Action.eval q) (committed next)
  have eq : tag cpu x.raw.label next .maximum = y :=
    inferred_clean (A:=x.raw.raw.seed) (B:=x.tree) (post:=x.raw.label.Maximum)
      next x.raw.label mount e u fun _ j => (maximum_valid h j).1
  obtain ⟨h',d⟩ := maximum_valid h u
  have drop : Shift cpu.data.M x.raw.raw.mem.snap.tree next.mem.snap.tree 0 :=
    sh.top cpu.data.M le_rfl
  have sv : Stored x.tree ⟨next,y⟩ := ⟨mount,h'.signs,stays s.ground.grid d,loc⟩
  have cl : Clear cpu.data.M (⟨next,y⟩ : State t m I K) := ⟨a.vacant,e,n _⟩
  exact ⟨_,_,graph x run eq,sv,u,cl,drop.drop (card_le_card d),w.maximum_payment pay⟩

end Covered

end
end FastLDMI.Global
