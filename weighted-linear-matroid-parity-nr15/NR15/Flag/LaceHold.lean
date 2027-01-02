import NR15.Flag.LacePair
/-! External pins, aliases, and literal reads are specified in
global coordinates of the run. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Lace
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Aux.Sluice NR15.Flag.Aux.Crossing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {d : Mem (Event F)}

variable {N K : ℕ} {s : Fin N → ℤ} {c : Bool}
    {D : Mem (Sluice.Entry F)} {uid : Fin N → ℕ} {Z : ℕ → Beam.Surface F N}
    {J : ℕ → Fin N} {Ψ : ℕ → Module.Dual F (Fin N → F)} {x : Source F}

open Ordered


variable {a b : Fin N} {M : Mem ℕ} {g : Pale.Batch.Fix F}
    {X Y : ℕ → Beam.Surface F N}

def sub (o : ℕ) (x : Source F) (t : ℕ) := o ≤ t ∧ t < o+depth x.1.1
def clear (D : Mem (Sluice.Entry F)) (o : ℕ) (x : Source F) (i : ℕ) :=
  i ∉ Tile.names x.2.1 ∧ ∀ t, sub o x t → i ≠ (D t).2.2.1
def writes (x : Source F) (i : ℕ) (w : Item F) := i ∈ Tile.names x.2.1 ∧ x.2.2 i = w

namespace View
local notation "W" => Beam.fill Y (X n) n
variable (y : View s uid n D (Beam.fill Y (X n) n) J o K r x Ψ)
    (series : Beam.Series s uid n D X Y J)
    (q : j ∈ Tile.names (cols x.1.1))
local notation "φ" => Beam.probe s (Prod.fst (Prod.snd (Prod.fst x))) (Ψ j)
local notation "prepared₀" => (setup (page x) j)

include y in
theorem passive (p : clear D o x i) : prepared₀ i = old x.1.1 j i := by
  rw [setup_off (v:=page x) p.1]
  apply Sluice.off
  intro t h
  have u : label x.1.1 t = (D (o+t)).2.2.1 :=
    congrArg (fun e => e.2.2.1) (y.window.same _ h)
  rw [u]
  exact p.2 _ ⟨by omega,by omega⟩

include y series q
theorem gauge (l : sub o x t) (p : (D t).2.2.1 ∉ Tile.names x.2.1) :
    prepared₀ (D t).2.2.1 = φ ((Y t).atRow (J t)) := by
  obtain ⟨u,h⟩ := l
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le u
  have r : l < depth x.1.1 := by omega
  have g : o+l < n := h.trans_le y.window.enough
  have v : label x.1.1 l = (D (o+l)).2.2.1 :=
    congrArg (fun e => e.2.2.1) (y.window.same _ r)
  rw [← v,y.sensor r q (v ▸ p),← ((series.source g).2 _ (series.phase _ g).hub).2]

theorem wake (l : sub o x t) (p : writes x i (relayAt F (uid a)))
    (e : a ∈ (Y t).dom) (w : t ≠ o → a ∉ (X t).dom)
    (c₀ : Beam.want s x.1.2.1 a) :
    prepared₀ i = φ ((Y t).atRow a) := by
  obtain ⟨u,h⟩ := l
  have g := h.trans_le y.window.enough
  have v : a ∈ (W o).dom := by
    rw [series.final_size (u.trans g.le),← series.final_size g.le]
    exact (series.source g).1 e
  have k : (W o).atRow a = (Y t).atRow a := by
    by_cases d : t = o
    · subst t;exact ((series.source g).2 _ e).2.symm
    exact series.dormant u g (w d) e
  rw [y.alias_at q p.1 p.2 v c₀,k]

theorem reuse (l : sub o x (t+1)) (h : o ≤ t)
    (p : (D t).2.2.1 ∉ Tile.names x.2.1) :
    prepared₀ (D t).2.2.1 = φ ((Y (t+1)).atRow (J t)) := by
  have m := l.2.trans_le y.window.enough
  rw [y.gauge series q ⟨h,Nat.lt_of_succ_lt l.2⟩ p,series.offered m,
    ← ((series.source (Nat.lt_of_succ_lt m)).2 _ (series.phase _ (Nat.lt_of_succ_lt m)).hub).2]

end View
end NR15.Flag.Aux.Lace
