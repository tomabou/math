import NR15.Flag.SwallowNews
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ} {v : Fin N → F} {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

namespace Receipt
variable (a)

theorem packet_eq : a.card.1 = a.out.packet :=
  congrArg Prod.fst (Vessel.terminal a.done).2

theorem belongs (h : cargo e.E a.out c j v) : a.arms c j v := by
  have k : j ∈ Crossing.support (a.T (e.len q)).list c := by
    rw [a.done.index];exact h.1
  have d := ((a.done.course.stored (e.nonempty q)).sequence.flags c).archived
    (Y:=Station.Node.arms ∘ a.T) (i:=e.len q) (t:=e.len q) le_rfl (.inl ⟨rfl,k⟩)
  refine ⟨Weave.saved_at (X:=Station.Node.list ∘ a.T) (i:=e.len q) le_rfl k,d.trans ?_⟩
  rw [Function.comp_apply,a.done.index]
  exact h.2

theorem delivered (j : Fin a.out.data.n) (c : Bool)
    (u : c = false ∨ a.out.data.tint j = 1) :
    a.arms c (Bundle.name a.card.1 j.val) (e.E (Fold.top q) (a.out.value j)) := by
  rw [a.packet_eq,← a.landed.lev]
  exact a.belongs (exposed a.finished.ready u)

theorem on_row (j : Fin N) : e.E (Fold.top q) (a.out.physical j) = a.Y j := by
  rw [← a.landed.lev,Y,rowsAt,a.done.index]
  rfl

theorem pasted (w : j ∈ Tile.names (News.shelf a.story).1)
    (z : Torch.Emits e.p e.Ψ q (late q) a.L j v) :
    Torch.Emits e.p e.Ψ q (late q) a.newGrid j v := by
  intro r d h
  rw [newGrid,News.copy,Tile.value,ite_eq_left ⟨by rw [a.audience];exact Torch.include_code h,w⟩]
  exact z r d h

theorem outside (w : j ∉ Tile.names (News.shelf a.story).1) :
    a.newGrid i j = a.u.L i j := by
  rw [newGrid,News.copy,Tile.value,ite_eq_right (fun h => w h.2)]
  rfl

theorem emits_row (m : a₀ ∈ Body e.p q) :
    Torch.Emits e.p e.Ψ q (late q) a.newGrid (e.uid a₀) (a.Y a₀) := by
  apply a.pasted ((a.member _).mpr (.inl ⟨_,m,rfl⟩))
  have z := a.finished.emitted.row
    (show a₀ ∈ Level.cell x a.out.level a.out.pivot by rw [final_area a.finished];exact m)
  rw [← a.on_row,← a.landed.lev]
  exact z

theorem emits_arm (h : cargo e.E a.out false j v) :
    Torch.Emits e.p e.Ψ q (late q) a.newGrid j v :=
  a.pasted ((a.member _).mpr (.inr h.1)) (a.finished.emitted _ _ (.inr h))

theorem other_key (m : a₀ ∉ Body e.p q) :
    a.newGrid i (e.uid a₀) = a.u.L i (e.uid a₀) := by
  apply a.outside
  intro h
  rcases (a.member _).mp h with ⟨j,g,l⟩|h
  · exact m ((e.keys.key_inj l) ▸ g)
  exact e.keys.key_safe a₀ (keeper (a.finished.names h))

theorem other_arm (q₂ : root e.p q) (r₁ : root e.p r) (g : r ≠ q)
    (w : j ∈ keepers e.K e.p e.stamp r) : a.newGrid i j = a.u.L i j := by
  apply a.outside
  intro h
  rcases (a.member _).mp h with ⟨_,_,rfl⟩|h
  · exact e.keys.key_safe _ (keeper w)
  exact g (e.keys.separate r₁ q₂ w (a.finished.names h))

theorem other_raw (j : Fin N) :
    a.newGrid i (Epoch.raw e.code j.val) = a.u.L i (Epoch.raw e.code j.val) := by
  apply a.outside
  intro h
  rcases (a.member _).mp h with ⟨k,_,g⟩|h
  · change e.ξ k.val = Epoch.raw e.code j.val at g
    rw [e.keys.legal,Zone.physical] at g
    have := e.keys.bound j
    omega
  have b : Flock.atoms e.code e.s false (Epoch.raw e.code j.val) (axis F j) :=
    ⟨j,mem_univ _,rfl,.inl rfl,rfl⟩
  exact e.keys.raw_safe b (keeper (a.finished.names h))
end Receipt
end NR15.Flag.Aux.Vessel.Win
