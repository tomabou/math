import Rank2.Forest.RebuildKit
import Rank2.Forest.UsePanel

/-! Inputs shared by the dense and the incremental post-movement
routines. Replacing the probe updates just the live channel. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Rebuild
open Fast Run Polynomial Circuit Internal Code

variable {m p d w h c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {A B : Wire} {g : Gauge K} {x : A K} {u : B K}
    {C : Mid m K} {R : EntryTable m p K} {v v₀ v' : Probe p K}
    {a : Fin m → K} {z : Fin d → K} {pay : ℕ → ℕ}
    {y : Code A (Expansion.Columns m p)} {l : Code B A}

structure Task (A : Wire) (d m p : ℕ) where
  alphabet : Code A (Point d)
  probe : Code A (Mat (Fin p) Unit)
  live : Code A (Mat (Line m) Unit)
  depot : Depot A m (Channel p) Unit

variable {T : Task A d m p}

structure Open (T : Task A d m p) (g : Gauge K) (x : A K) (c w h : ℕ) (pay : ℕ → ℕ)
    (z : Fin d → K) (a : Fin m → K) (C : Mid m K) (R : EntryTable m p K)
    (v v₀ : Probe p K) : Prop where
  alphabet : Stage.Alphabet g c z
  grid : Meets (T.alphabet.run (height g) x) z 0 0
  probe : Meets (T.probe.run (height g) x) v 0 0
  live : Meets (T.live.run (height g) x) (R*v) 0 0
  depot : Delayed g T.depot x (Board.place C R v v₀) a w h pay
  size : p ≤ 4*width m
  read : 4 ≤ w
  peak : 2 ≤ h
  cap : ((m+1)*(2*c+7)) ≤ h
  right : Small g h R
  images : ∀ v : Probe p K, Small g ((m+1)*(2*c+7)) v → Small g h (R*v)

def Task.pull (T : Task A d m p) (l : Code B A) : Task B d m p :=
  ⟨.seq l T.alphabet,.seq l T.probe,.seq l T.live,T.depot.pull l⟩

theorem Open.pull (ht : Open T g x c w h pay z a C R v v₀)
    (hl : Meets (l.run (height g) u) x 0 0) :
    Open (T.pull l) g u c w h pay z a C R v v₀ :=
  ⟨ht.alphabet,seq_meets hl ht.grid,seq_meets hl ht.probe,
    seq_meets hl ht.live,ht.depot.pull hl,ht.size,ht.read,ht.peak,ht.cap,ht.right,ht.images⟩

def Task.core (T : Task A d m p) : Bank A (Line m) (Line m) :=
  fun i j => T.depot.base (.core i j)

theorem Open.core (ht : Open T g x c w h pay z a C R v v₀) :
    Delivers g T.core x C w h := fun _ _ => ht.depot.base _

theorem Open.current (ht : Open T g x c w h pay z a C R v v₀) :
    Delivers g (Code.get T.live) x (R*v) 4 h :=
  Delivers.read (ht.live.weaken le_rfl (Nat.zero_le _))
    (fun i _ => (ht.depot.base (.terminal i Board.live)).small)

def Task.switch (T : Task A d m p) (y : Code A (Expansion.Columns m p)) :
    Reader A (Key m (Channel p) Unit)
  | .terminal i (.inr false) => Code.get (.seq y .snd) i ()
  | key => T.depot.base key

def Current (g : Gauge K) (c : ℕ) (R : EntryTable m p K) (v' : Probe p K)
    (t : Expansion.Columns m p K) :=
  t = (v',R*v') ∧ Small g ((m+1)*(2*c+7)) v'

theorem Open.switched (ht : Open T g x c w h pay z a C R v v₀)
    {t : Expansion.Columns m p K} (hy : Meets (y.run (height g) x) t 0 0)
    (hc : Current g c R v' t) :
    Supplies g (T.switch y) x (Board.place C R v' v₀).read w h := by
  obtain ⟨rfl,hv⟩ := hc
  have hs : Meets ((Code.snd (A := Mat (Fin p) Unit) (B := Mat (Line m) Unit)).run
      (height g) (v',R*v')) (R*v') 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  rintro (⟨i,j⟩|⟨i,j|(_|_)⟩|⟨k⟩)
  · exact ht.depot.base (.core i j)
  · exact ht.depot.base (.terminal i (.inl j))
  · exact ⟨(get_meets _ _ (seq_meets hy hs)).weaken ht.read (Nat.zero_le _),
      ht.images v' hv i ()⟩
  · exact ht.depot.base (.terminal i (.inr true))
  · exact ht.depot.base (.frozen k)

theorem cap (D : Support m) (c : ℕ) :
    (count D + 1)*(2*c+7) ≤ (m+1)*(2*c+7) :=
  Nat.mul_le_mul_right _ (Nat.add_le_add_right (Charge.count_le _) _)

end Rank2.Forest.Rebuild
