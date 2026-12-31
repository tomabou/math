import Rank2.Forest.RebuildFull

/-! A dense depot needs no rectangular products. Both strips are
copied from the supplied tables and two previously evaluated columns. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Rebuild
open Fast Run Polynomial Circuit Internal Code Bundle

variable {m p d s h c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {A : Wire} {g : Gauge K} {x : A K} {T : Task A d m p}
    {C : Mid m K} {R : EntryTable m p K} {v v₀ : Probe p K}
    {a : Fin m → K} {z : Fin d → K} {Y : Memory m p}
    {f : Bank A (Line m) (Line m)} {r : Bank A (Line m) (Fin p)}
    {b u : Bank A (Line m) Unit} {X : Code A (Point m)}

def reader (f : Bank A (Line m) (Line m)) (r : Bank A (Line m) (Fin p))
    (b u : Bank A (Line m) Unit) : Reader A (Key m (Channel p) Unit)
  | .core i j => f i j
  | .terminal i (.inl j) => r i j
  | .terminal i (.inr false) => b i ()
  | .terminal i (.inr true) => u i ()
  | .frozen _ => .lit false

theorem supplies (hf : Delivers g f x C 4 h) (hr : Delivers g r x R 4 h)
    (hb : Delivers g b x (R*v) 4 h) (hu : Delivers g u x (R*v₀) 4 h) (hh : 2 ≤ h) :
    Supplies g (reader f r b u) x (Board.place C R v v₀).read 4 h := by
  rintro (⟨i,j⟩|⟨i,j|(_|_)⟩|⟨k⟩)
  · exact hf i j
  · exact hr i j
  · exact hb i ()
  · exact hu i ()
  · exact (Gives.zero g x).weaken (by decide) hh

def display (q : Reader A (Key m (Channel p) Unit)) (σ : Fin s → Fin m) :
    Code A (Strips m s (Channel p)) :=
  .pair (.matrix fun i j => q (.core i (atLine σ j)))
    (.matrix fun i j => match j with
      | .inl k => q (.core (atLine σ i) k)
      | .inr k => q (.terminal (atLine σ i) k))

def price (m p s : ℕ) :=
  matCost (m*2) (s*2) 4 + matCost (s*2) (m*2+(p+2)) 4

theorem displayed {q : Reader A (Key m (Channel p) Unit)}
    (hq : Supplies g q x (Board.place C R v v₀).read 4 h) (σ : Fin s → Fin m) :
    Meets ((display q σ).run (height g) x) (strips (Board.place C R v v₀) σ)
      (price m p s) h := by
  have hl : Delivers g (fun i j => q (.core i (atLine σ j))) x
      ((Board.place C R v v₀).leftStrip σ) 4 h := fun _ _ => hq _
  have hr : Delivers g (fun i j => match j with
      | .inl k => q (.core (atLine σ i) k)
      | .inr k => q (.terminal (atLine σ i) k)) x
      ((Board.place C R v v₀).rightStrip σ) 4 h := by
    rintro i (j|j)
    · exact hq (.core (atLine σ i) j)
    · exact hq (.terminal (atLine σ i) j)
  have hm := pair_meets hl.pack hr.pack
  rw [Board.width,max_self,show Fintype.card (Line m) = m*2 by simp [Line],
    show Fintype.card (Line s) = s*2 by simp [Line]] at hm
  exact hm

def direct (X : Code A (Point m)) (q : Reader A (Key m (Channel p) Unit)) :
    Depot A m (Channel p) Unit :=
  ⟨X,q,fun B => display q (Component.points B)⟩

theorem direct_ok {q : Reader A (Key m (Channel p) Unit)}
    (hx : Cost g X x a 0 h)
    (hq : Supplies g q x (Board.place C R v v₀).read 4 h) :
    Delayed g (direct X q) x (Board.place C R v v₀) a 4 h (price m p) :=
  ⟨hx,hq,⟨hx.low,fun i j => (hq (.core i j)).small,fun i j => (hq (.terminal i j)).small⟩,
    fun _ => displayed hq _⟩

end Rank2.Forest.Rebuild
