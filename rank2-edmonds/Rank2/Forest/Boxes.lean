import Rank2.Forest.ConnectedJobs

/-!
# A separate principal-block interface
When a medium phase inspects many small components it materializes
only requested square submatrices. The cost can depend on the block
size as well as the lazy update width.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Inner
open Internal Circuit Component Bundle Screening Code Run Polynomial

variable {A : Wire} {H K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {a : A K} {m p d w c h : ℕ} {cost : ℕ → ℕ} {C : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x : Fin m → K} {z : Fin d → K}
    {q : Depot A m (Channel p) Unit} {Z : Code A (Point d)}
    {r : Catalogue d m} {D ε : ℝ} {P : ℕ[X]} {F : Atlas m H}
    {U : Finset H} {single : Bool} {b : Right m K}

abbrev Boxes (A : Wire) (m : ℕ) :=
  ∀ B : Support m, Code A (Mat (Line (count B)) (Line (count B)))

def Boxed (g : Gauge K) (E : Boxes A m) (a : A K) (C : Mid m K) (pay : ℕ → ℕ) (h : ℕ) :=
  ∀ B, Reads g (E B) a (subB (points B) C) (pay (count B)) h

variable {E : Boxes A m} {pay : ℕ → ℕ}

def Boxes.pull {A' : Wire} (E : Boxes A m) (p : Code A' A) : Boxes A' m :=
  fun B => .seq p (E B)

theorem Boxed.pull {A' : Wire} (he : Boxed g E a C pay h) {p : Code A' A} {y : A' K}
    (hp : Meets (p.run (height g) y) a 0 0) :
    Boxed g (Boxes.pull E p) y C pay h := fun B =>
  (seq_meets hp (he B)).weaken (by omega) (by omega)

theorem Boxed.before {A' : Wire} (he : Boxed g E a C pay h) (y : A' K) :
    Boxed g (Boxes.pull E .fst) (a,y) C pay h := he.pull ⟨rfl,le_rfl,le_rfl⟩

theorem Boxed.widen {H : ℕ} (he : Boxed g E a C pay h) (hh : h ≤ H) :
    Boxed g E a C pay H := fun B => (he B).weaken le_rfl hh

def ask (single : Bool) (Z : Code A (Point d)) (q : Depot A m (Channel p) Unit)
    (r : Catalogue d m) (F : Atlas m H) (U : Finset H) (E : Boxes A m) :=
  screen single (fun i => test Z q.base (F.tree i) (points_cover _) (E (F.set i))
    (r _ (Charge.count_le _)).tell) U (size F)

def askFee (F : Atlas m H) (D ε : ℝ) (w : ℕ) (pay : ℕ → ℕ) (i : H) :=
  fee D ε (size F i) w (pay (size F i))

theorem asked (hr : Uniform r D ε P) (hq : Delayed g q a (Board.place C R v u) x w h cost)
    (hz : Meets (Z.run (height g) a) z 0 0) (hg : Stage.Alphabet g c z)
    (hs : ∀ i ∈ U, Bridge.Safe (F.tree i) C (R*v)) (he : Boxed g E a C pay h) :
    Flows g (ask single Z q r F U E) a
      (Answer single (size F) (askFee F D ε w pay) (label F C (R*v)) U a)
      (P.eval (c+h+d+m)) := by
  apply screened
  intro i hi
  have hk := Charge.count_le (F.set i)
  obtain ⟨n,Q,hQ,hn,hH⟩ := (hr _ hk).query w (pay (size F i)) c h
  obtain ⟨e,hb,hf⟩ := decision (points_cover _) hq.base hz hg (he _) (hs i hi) hQ
  exact ⟨e,_,hb.weaken le_rfl (hH.trans (eval_mono P (by omega))),hn,hf⟩

end Rank2.Forest.Inner
