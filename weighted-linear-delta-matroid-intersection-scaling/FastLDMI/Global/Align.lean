import FastLDMI.Global.Cost

/-! # Restriction of distances and locality under tree normalization -/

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

theorem license_align {x z} :
    (engine cpu).Good x A₀ b → (cache cpu v).active z x → (cache cpu v).height x ≤ (engine cpu).peak + 2*(engine cpu).data.M →
    ∃ out p, (engine cpu).call x (.align ((engine cpu).normalize x).out) out p ∧
    (engine cpu).views.ok ((engine cpu).normalize x).out out ∧ (engine cpu).views.face out = (engine cpu).face x ∧
    (cache cpu v).active z ⟨((engine cpu).normalize x).out,out⟩ ∧ (cache cpu v).height ⟨((engine cpu).normalize x).out,out⟩ ≤ (cache cpu v).height x ∧
      p + (cache cpu v).reserve z ⟨((engine cpu).normalize x).out,out⟩ ≤ (cache cpu v).reserve z x + unitCost cpu v k*(engine cpu).data.M := by
  intro g a _
  obtain ⟨s,h⟩ := engine_good g
  have run : command cpu x.tree x.raw.raw (.align ((engine cpu).normalize x).out) x.raw.raw 1 :=
    ⟨rfl,rfl⟩
  have e : (engine cpu).views.ok ((engine cpu).normalize x).out x.raw :=
    s.align h List.mem_finRange
  exact ⟨x.raw,17,graph x run rfl,e,rfl,a,le_rfl,
    by
      change 17+(cache cpu v).reserve z x ≤ (cache cpu v).reserve z x + unitCost cpu v k*cpu.data.M
      have := w.quick cpu.data.large
      omega⟩

theorem license_normalize {x} :
    (engine cpu).Good x A₀ b → (cache cpu v).clear x → (cache cpu v).height x ≤ (engine cpu).peak →
    ∃ out p, (engine cpu).call x (.align ((engine cpu).normalize x).out) out p ∧
    (engine cpu).views.ok ((engine cpu).normalize x).out out ∧ (engine cpu).views.face out = (engine cpu).face x ∧
    (cache cpu v).clear ⟨((engine cpu).normalize x).out,out⟩ ∧ (cache cpu v).height ⟨((engine cpu).normalize x).out,out⟩ ≤ (cache cpu v).height x ∧ p ≤ unitCost cpu v k*(engine cpu).n := by
  intro g a _
  obtain ⟨s,h⟩ := engine_good g
  have run : command cpu x.tree x.raw.raw (.align ((engine cpu).normalize x).out) x.raw.raw 1 :=
    ⟨rfl,rfl⟩
  have e : (engine cpu).views.ok ((engine cpu).normalize x).out x.raw :=
    s.align h List.mem_finRange
  exact ⟨x.raw,17,graph x run rfl,e,rfl,a,le_rfl,(by decide : 17 ≤ 128).trans (w.quick w.pos)⟩

end Covered

end
end FastLDMI.Global
