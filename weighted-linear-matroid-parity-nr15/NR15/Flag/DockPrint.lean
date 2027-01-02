import NR15.Flag.DockMap
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}

namespace Dock
open Matrix

def job (e : Scene F N m x) (s : Lane) (G : Grid F) :=
  ((s,(N,Level.count x,e.code)),G)
abbrev Job (F : Type) := (Lane × ℕ × ℕ × Epoch.Codes) × Grid F
def fromL (x : Job F) (i j : ℕ) := x.2 (label x.1.1 i) (Epoch.raw x.1.2.2.2 j)
def fromR (x : Job F) (i j : ℕ) := x.2 (Epoch.raw x.1.2.2.2 i) (label x.1.1 j)
def fromS (x : Job F) (i j : ℕ) := x.2 (label x.1.1 i) (label x.1.1 j)
def print (x : Job F) : Aux.Table F :=
  ((width x.1.1,height x.1.1),
   rectangle (height x.1.1) x.1.2.1 (fromL x),
   rectangle x.1.2.2.1 (width x.1.1) (fromR x),
   rectangle (height x.1.1) (width x.1.1) (fromS x))

structure Layout (d : Contour e) (s : Lane) : Prop where
  size : height s ≤ width s
  all : ∀ i, i < width s → ∃ v, pack d false (label s i) v
  find : ∀ c i v, pack d c i v → ∃ j, j < width s ∧ label s j = i
  ink : ∀ i, i < width s → (i < height s ↔ ∃ v, pack d true (label s i) v)
  inject : ∀ i j, i < width s → j < width s → label s i = label s j → i = j

theorem listing {s₀ : Mix.Shelf} (r : Mix.Records s₀ (pack d₀))
    (extends₀ : ∀ c i v, pack d₀ c i v → ∃ w, pack d₀ false i w) :
    Layout d₀ (order s₀) := by
  refine ⟨valid _,?_,?_,fun _ w => (black _ w).trans (r _ _),injective _⟩
  · intro i m
    rcases (covers s₀ _).mp ⟨i,m,rfl⟩ with h|h
    · obtain ⟨v,k⟩ := (r _ _).mp h
      exact extends₀ _ _ _ k
    exact (r _ _).mp h
  intro c i v h
  exact (covers _ _).mpr (.inr ((r _ _).mpr (extends₀ _ _ _ h)))

namespace Layout
variable {s₀ : Lane} (u₀ : Layout d₀ s₀)
def value (u₀ : Layout d₀ s₀) (i : ℕ) :=
  if h : i < width s₀ then (u₀.all i h).choose else 0

theorem read (b : i < width s₀) : pack d₀ false (label s₀ i) (u₀.value i) := by
  rw [value,dite_eq_left b];exact (u₀.all i b).choose_spec

theorem match_value (m : d₀.describes 0 M) (b : i < width s₀)
    {v' : Fin N → F} (w : pack d₀ c (label s₀ i) v') : u₀.value i = v' :=
  m.good.valid _ _ _ _ _ (subset _ _ _ _ (u₀.read b)) (subset _ _ _ _ w)

theorem inked (m : d₀.describes 0 M) (b : i < height s₀) :
    pack d₀ true (label s₀ i) (u₀.value i) := by
  obtain ⟨v,h⟩ := (u₀.ink i (b.trans_le u₀.size)).mp b
  rw [u₀.match_value m (b.trans_le u₀.size) h];exact h

theorem stored (m : d₀.describes 0 M) (k : d₀.valid 0 G) (p : Truth d₀) :
    Aux.Stored e.A (Level.count x) u₀.value (print (job e s₀ G)) := by
  refine ⟨u₀.size,?_,?_,?_,?_⟩
  · intro i b j w
    exact (p _ _ (u₀.read b) j w).trans (u₀.ink _ b).symm
  · intro i b j
    have r := k false _ _ (subset _ _ _ _ (u₀.inked m b)) (Epoch.raw e.code j.val)
      (axis F j) (.inl (.inl ⟨_,mem_univ _,rfl,Or.inl rfl,rfl⟩))
    change rectangle (height s₀) N _ i j.val = _
    rw [rectangle_in _ (show i < height s₀ from b) j.isLt]
    refine r.trans ?_
    change u₀.value i ⬝ᵥ e.A *ᵥ axis F j = _
    rw [dotProduct_mulVec,dot_axis]
  · intro i b j h
    have r := k false (Epoch.raw e.code i.val) (axis F i)
      (.inl (.inl ⟨_,mem_univ _,rfl,Or.inr ((sort e i).mp b),rfl⟩))
      _ _ (subset _ _ _ _ (u₀.read h))
    change rectangle (Level.count x) (width s₀) _ i.val j = _
    rw [rectangle_in _ b (show j < width s₀ from h)]
    refine r.trans ?_
    change axis F i ⬝ᵥ e.A *ᵥ u₀.value j = _
    rw [axis_dot]
  intro i b j h
  change rectangle (height s₀) (width s₀) _ i j = _
  rw [rectangle_in _ (show i < height s₀ from b) (show j < width s₀ from h)]
  exact k false _ _ (subset _ _ _ _ (u₀.inked m b)) _ _ (subset _ _ _ _ (u₀.read h))

theorem kept {S : Set (Fin N)} (g : Kept d₀ S) :
    Aux.Supported (print (job e s₀ G)) u₀.value S := fun _ h => g _ _ (u₀.read h)
end Layout
end Dock
end NR15.Flag.Aux.Vessel.Win

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}

namespace Dock
variable {I : Type} {T : I → ℝ}
def bounded (x : Job F) (r : ℝ) :=
  ((width x.1.1):ℝ) ≤ r ∧ (x.1.2.1:ℝ) ≤ r ∧
  ((height x.1.1):ℝ) ≤ r ∧ (x.1.2.2.1:ℝ) ≤ r ∧
  ((height x.1.1):ℝ)*x.1.2.1 ≤ r ∧
  ((x.1.2.2.1):ℝ)*width x.1.1 ≤ r ∧ ((height x.1.1):ℝ)*width x.1.1 ≤ r

theorem paid_print {u : I → Job F} (b : Budget T) (g : ∀ i, bounded (u i) (T i)) :
    Paid F u (print ∘ u) T := by
  have w : Fixed F (fun x : Job F => width x.1.1) := by circuit
  have h : Fixed F (fun x : Job F => height x.1.1) := by circuit
  have v : Fixed F (fun x : Job F => x.1.2.1) := by circuit
  have z : Fixed F (fun x : Job F => x.1.2.2.1) := by circuit
  have l := h.payRect v (show Fixed F
    (fun x : (Job F × ℕ) × ℕ => fromL x.1.1 x.1.2 x.2) by circuit) u b
    (fun i => ⟨(g i).2.2.1,(g i).2.1,(g i).2.2.2.2.1⟩)
  have r := z.payRect w (show Fixed F
    (fun x : (Job F × ℕ) × ℕ => fromR x.1.1 x.1.2 x.2) by circuit) u b
    (fun i => ⟨(g i).2.2.2.1,(g i).1,(g i).2.2.2.2.2.1⟩)
  have s := h.payRect w (show Fixed F
    (fun x : (Job F × ℕ) × ℕ => fromS x.1.1 x.1.2 x.2) by circuit) u b
    (fun i => ⟨(g i).2.2.1,(g i).1,(g i).2.2.2.2.2.2⟩)
  exact ((w.pair h).paid u b).pair (l.pair (r.pair s))
end Dock

namespace Change
variable (g : Change e₂ e evt hits α π) (D : Ledger e₂ v₂)

theorem all (c : Bool) (i : ℕ) (v : Fin N₂ → F)
    (h : Dock.pack (D.keep g.old_cache) c i v) :
    ∃ w, Dock.pack (D.keep g.old_cache) false i w := by
  rcases h with ⟨z,r,_,m⟩|⟨j,n,k,_,l⟩
  · change D.cells (Ridge.cut e₂.p evt) z c i v at m
    rw [Ledger.cells,dite_eq_left r] at m
    split at m
    · exact False.elim m
    next t =>
      obtain ⟨n,_⟩ := m
      obtain ⟨j,y,k⟩ := Weave.mem_saved.mp n
      have w := Weave.saved_at y (Mix.all_wanted k)
      suffices ∃ w, (D.keep g.old_cache).C z false i w from
        this.imp fun _ v => .inl ⟨z,r,trivial,v⟩
      change ∃ w, D.cells (Ridge.cut e₂.p evt) z false i w
      rw [Ledger.cells,dite_eq_left r,ite_eq_right t]
      exact ⟨_,w,rfl⟩
  exact ⟨v,.inr ⟨j,n,k,Or.inl rfl,l⟩⟩

def lane (x₂ x : Cabinet F) (evt : Log) (e₂ : Scene F N₂ m₂ x₂) (M : Ramp.Rack.ListAt) :=
  Dock.order (Dock.manifest (Dock.shipment e₂ (erase x₂ x evt).2 M))

theorem layout (c₂ : Complete e₂.p) (c₁ : Complete e.p)
    (m : (D.keep g.old_cache).describes 0 M) :
    Dock.Layout (D.keep g.old_cache) (lane x₂ x evt e₂ M) :=
  Dock.listing (Dock.catalog (fun q =>
    erased e₂.p e.p e₂.env.inc g.kept c₂ c₁ q) m) (g.all D)
end Change
end NR15.Flag.Aux.Vessel.Win
