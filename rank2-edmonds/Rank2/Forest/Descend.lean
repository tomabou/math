import Rank2.Forest.RouteNodes

/-!
# One charged descent
Both updates translate only the parent strips. Their sparse base
readers retain the accumulated factors at an additive cost per level.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Internal Circuit Duo Component Palette Run Code

variable {A : Wire} {m d h n : ℕ} {I J T K : Type}
    [Fintype I] [Online.Address I] [Fintype J] [Field K] [DecidableEq K] {g : Gauge K}
    {P Q R S : Palette m J T K} {c : J} {N : Node m I}
    {x y u t : Fin m → K} {L : Capacity} {E : Engine d m J}
    {q r : Desk A m J T (count N.area)} {e : Marks m I}
    {a : A K} {Z : Code A (Point d)} {z : Fin d → K}

@[macro_inline] abbrev Step (N : Node m I) (J : Type) :=
  Both (Point m) (Both (Mat (Line m) (Line (count N.area)))
    (Both (Mat (Line m) (Line (count N.area))) (Mat (Line (count N.area)) (Palette.East m J))))

@[macro_inline] abbrev Down (A : Wire) (N : Node m I) (J : Type) :=
  Both (Both (Both A (Couple m)) (Step N J)) (Step N J)

def original (N : Node m I) (q : Desk A m J T (count N.area)) :
    Desk (Down A N J) m J T (count N.area) :=
  ((q.pull .fst).pull .fst).pull .fst

def near (N : Node m I) (q : Desk A m J T (count N.area)) :
    Desk (Down A N J) m J T (count N.area) :=
  (q.pull .fst).landed.pull .fst

def far (N : Node m I) (r : Desk A m J T (count N.area)) :
    Desk (Down A N J) m J T (count N.area) :=
  ((r.pull .fst).pull .fst).landed

def carry (N : Node m I) (J : Type) (Z : Code A (Point d)) :
    Code (Down A N J) (Point d) := .seq .fst (.seq .fst (.seq .fst Z))

def descend (E : Engine d m J) (Z : Code A (Point d)) (N : Node m I) (c : J)
    (q r : Desk A m J T (count N.area)) :
    Flow A (fun _ : I → Bool => Down A N J) :=
  (mark N c q r).bind fun e =>
    let σ := points N.area
    let p := E.jump (count N.area)
    .keep (divide E Z N c q r e) <|
      .keep ((q.pull .fst).slide σ (.seq .snd .fst) p) <|
      .keep (((r.pull .fst).pull .fst).slide σ (.seq .fst (.seq .snd .snd)) p) <|
        (readAll N c (original N q) (near N q)).bind fun b => Flow.label (favor b)

structure Prepared (N : Node m I) (Z : Code A (Point d)) (q r : Desk A m J T (count N.area))
    (g : Gauge K) (L : Capacity) (h n : ℕ) (c : J)
    (P : Palette m J T K) (x : Fin m → K) (Q : Palette m J T K) (y : Fin m → K)
    (z : Fin d → K) (f : I → Bool) (a : Down A N J K) : Prop where
  grid : Alphabet g L (carry N J Z) a z
  start : Loaded g L n (original N q) a P x (points N.area)
  next : ∃ R S u t, Midway N g h c P x Q y R u S t ∧
    Loaded g L n (near N q) a R u (points N.area) ∧
    Loaded g L n (far N r) a S t (points N.area) ∧
    (∀ i, f i = true ↔ Distinct c (N.edge i) P R)

def descendW (L : Capacity) (N : Node m I) :=
  3*N.mass*L.rate + ((1024*N.mass+9)*L.rate +
    ((count N.area+1)*L.rate + ((count N.area+1)*L.rate + Fintype.card I*L.rate)))


theorem descended (hE : Rated E L) (hL : Limits L h) (hz : Alphabet g L Z a z)
    (hp : Loaded g L (n+1) q a P x (points N.area))
    (hq : Loaded g L (n+1) r a Q y (points N.area))
    (hx : Stage.Bounded g h x) (hy : Stage.Bounded g h y)
    (hd : Diff N c P x Q y) (hs : count N.area ≤ L.size) (hu : 1024*N.mass ≤ L.length) :
    Arrives g (descend E Z N c q r) a (Prepared N Z q r g L h n c P x Q y z)
      (descendW L N) L.peak := by
  have h₁ := mark_ok hE hL hp hq hd
  unfold descend descendW
  refine (Arrives.bind (v := (1024*N.mass+9)*L.rate +
    ((count N.area+1)*L.rate + ((count N.area+1)*L.rate + Fintype.card I*L.rate)))
    (b := L.peak) h₁ ?_).weaken le_rfl (by omega)
  rintro e a' ⟨he,ha⟩
  subst a'
  have h₂ := divide_ok hE hL hz hp hq hx hy hd he hs hu
  refine (Arrives.run (v := (count N.area+1)*L.rate +
    ((count N.area+1)*L.rate + Fintype.card I*L.rate)) (b := L.peak) h₂ ?_).weaken
      le_rfl (by omega)
  rintro ⟨u,t⟩ ⟨R,S,hm⟩
  have hu : Stage.Bounded g L.point u :=
    fun i => (hm.small i).trans (by have := hL.room; omega)
  have ht : Stage.Bounded g L.point t :=
    fun i => (hm.small' i).trans (by have := hL.room; omega)
  have hc : Low g L.height (Couple m) (u,t) :=
    ⟨fun i => (hu i).trans hE.point_le,fun i => (ht i).trans hE.point_le⟩
  have hv := Cost.snd a hc
  have hp' := hp.before (D := Couple m) (u,t)
  have hq' := hq.before (D := Couple m) (u,t)
  obtain ⟨b,hb,hb'⟩ := hp'.slide hE hs hv.left hu hm.first (hm.low.mono N.lower_in).range
  have hr : Cost g (.seq .fst (.seq .snd .snd)) ((a,(u,t)),b) t 0 L.height :=
    ⟨(seq_meets (show Meets ((Code.fst (A := Both A (Couple m)) (B := Step N J)).run
      (height g) ((a,(u,t)),b)) (a,(u,t)) 0 0 from ⟨rfl,le_rfl,le_rfl⟩)
      hv.right.run).weaken le_rfl (by omega),hv.right.low⟩
  obtain ⟨k,hk,hk'⟩ := (hq'.before (D := Step N J) b).slide hE hs hr ht hm.second
    (hm.low'.mono N.lower_in).range
  have h₃ := ((hp'.before (D := Step N J) b).before (D := Step N J) k).reduce
    (Nat.le_succ n)
  have h₄ := hb'.before (D := Step N J) k
  have h₅ := readAll_ok hL h₃ h₄ hd.left hm.keep
  have hz' := ((hz.before (D := Couple m) (u,t)).before (D := Step N J) b).before (D := Step N J) k
  refine (Arrives.keep hb (Arrives.keep hk (Arrives.bind (v := 0) (b := 0) h₅ ?_))).weaken
    (by omega) (by omega)
  rintro i b' ⟨hi,hi'⟩
  subst b'
  exact Arrives.label ⟨hz',h₃,R,S,u,t,hm,h₄,hk',readAll_favor hi⟩

end Rank2.Forest.Secant
