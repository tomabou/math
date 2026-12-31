import Rank2.Forest.Opening

/-! Closing the loop as an operation on stationary restrictions.
The zero-row left matrix rules out every numerical gain. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Still
open Internal Space Meso Meso.Delay Code Run Circuit Station Loop
open scoped Classical

variable {m p c u h d w b i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {C : Mid m K} {R : EntryTable m p K}
    {v : Probe p K} {g : Gauge K} {z : Fin d → K} {x : Fin m → K}
    {f : Rates} {j : Design m 0 p} {Y Z : Memory m p} {T : Assets f d m p}
    {A B : Wire} {P : B K → Prop} {a : A K} {k : Next m p A B}

def receive (d m p : ℕ) : Code (Station.Input d m p) (Seed d m 0 p) :=
  .pair .fst (.pair (.seq .snd (.seq .snd (.seq .snd .fst)))
    (.pair (.pair (.matrix fun _ _ => .lit false)
      (.pair (.seq .snd .fst) (.seq .snd (.seq .snd .fst))))
      (.seq .snd (.seq .snd (.seq .snd .snd)))))

theorem received (g : Gauge K) (z : Fin d → K) (C : Mid m K) (R : EntryTable m p K)
    (x : Fin m → K) (v : Probe p K) :
    Ref g (receive d m p) (z,C,R,x,v) (seed z x 0 C R v) := by
  let A := Station.Input d m p
  let a : A K := (z,C,R,x,v)
  have hd : Delivers g (fun _ _ => .lit false) a
      (0 : Matrix (Fin 0) (Line m) K) 0 0 := fun i => Fin.elim0 i
  have he : Ref g (.matrix (fun _ _ => .lit false)) a
      (0 : Matrix (Fin 0) (Line m) K) :=
    hd.pack.weaken (by simp [matCost]) le_rfl
  exact Ref.pair ⟨rfl,le_rfl,le_rfl⟩ (Ref.pair ⟨rfl,le_rfl,le_rfl⟩
    ((he.pair (Ref.pair ⟨rfl,le_rfl,le_rfl⟩ ⟨rfl,le_rfl,le_rfl⟩)).pair
      ⟨rfl,le_rfl,le_rfl⟩))

def chart (y : Closing m 0 p K) : Chart m p K :=
  (y.1.2.1,y.1.2.2,y.2.1,y.2.2)

omit [DecidableEq K] in
theorem result {y : Closing m 0 p K} (hs : j.single = true)
    (ha : Halt j g c (max h c) Y Z x (0 : Matrix (Fin 0) (Line m) K) C R y) :
    Result Y Z g c h C R x y.1.2.1 y.1.2.2 y.2.1 y.2.2 := by
  obtain ⟨o,V,ho,hf⟩ := ha.report
  have hz : o.demand = 0 := by
    simpa [Visit.Advance,hs] using hf
  obtain ⟨S,hS,_,_,hC,hR⟩ := ha.quiet
  exact ⟨⟨S,hS,hC,hR⟩,ho.fixed ha.prepared (j.full hs) hz,ha.bounded,ha.fresh,
    ha.small,ha.decreases,ha.active⟩

abbrev Outer (A : Wire) (d m p : ℕ) := Both A (Station.Input d m p)

def stop (d : ℕ) (Y : Memory m p) (k : Next m p A B) : Code (Outer A d m p) B :=
  .seq (.pair .fst (.seq .snd .snd)) (k Y)

def reply (d : ℕ) (Y : Memory m p) (k : Next m p A B) :
    ∀ r : Option (Memory m p), Code (Both (Outer A d m p) (End 0 r)) B
  | none => .seq .fst (stop d Y k)
  | some Z =>
    .seq (.pair (.seq .fst .fst)
      (.pair (.seq .snd (.seq .fst (.seq .snd .fst)))
        (.pair (.seq .snd (.seq .fst (.seq .snd .snd))) (.seq .snd .snd)))) (k Z)

def call (Y : Memory m p) (T : Assets f d m p) (j : Design m 0 p) (k : Next m p A B) :
    Code (Outer A d m p) B :=
  .keep (.seq .snd (receive d m p))
    (openFirst Y T j _ _ (stop d Y k) (reply d Y k))

theorem replied {y : Closing m 0 p K} {d : ℕ} {ξ : Station.Input d m p K}
    (hk : Runs g (k Z) (a,chart y) P w h) :
    Runs g (reply d Y k (some Z)) ((a,ξ),y) P w h := by
  obtain ⟨z,hz,hu⟩ := hk
  refine ⟨z,?_,hu⟩
  exact (seq_meets (show Meets ((Code.pair (.seq .fst .fst)
      (.pair (.seq .snd (.seq .fst (.seq .snd .fst)))
        (.pair (.seq .snd (.seq .fst (.seq .snd .snd))) (.seq .snd .snd))) :
      Code (Both (Outer A d m p) (Closing m 0 p)) _).run (height g) ((a,ξ),y))
      (a,chart y) 0 0 from ⟨rfl,le_rfl,le_rfl⟩) hz).weaken (zero_add _).le
      (max_eq_right (Nat.zero_le _)).le

end Rank2.Forest.Epoch.Still

