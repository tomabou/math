import Rank2.Forest.CompareAll

/-!
# One simultaneous bisection
The updated centers agree on the first half. The original left
endpoint and the new right endpoint disagree for every obligation.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Internal Circuit Duo Component Palette Run Code

variable {A : Wire} {m d h n v : ℕ} {I J T K : Type}
    [Fintype I] [Online.Address I] [Field K] {g : Gauge K}
    {P Q R S : Palette m J T K} {c : J} {N : Node m I}
    {x y u t : Fin m → K} {L : Capacity} {E : Engine d m J}
    {q r : Desk A m J T (count N.area)} {e : Marks m I}
    {a : A K} {Z : Code A (Point d)} {z : Fin d → K}

def Node.lower (N : Node m I) := (bisect N.axes).left

def Node.upper (N : Node m I) := (bisect N.axes).right

theorem Node.lower_in (N : Node m I) : Inside N.lower N.area :=
  (bisect N.axes).first.trans N.ax

theorem Node.upper_in (N : Node m I) : Inside N.upper N.area :=
  (bisect N.axes).last.trans N.ax

structure Midway (N : Node m I) (g : Gauge K) (h : ℕ) (c : J)
    (P : Palette m J T K) (x : Fin m → K) (Q : Palette m J T K) (y : Fin m → K)
    (R : Palette m J T K) (u : Fin m → K) (S : Palette m J T K) (t : Fin m → K) : Prop where
  first : Aligned P x R u
  second : Aligned Q y S t
  low : Within N.lower x u
  low' : Within N.lower y t
  high : Within N.upper u t
  small : Stage.Bounded g h u
  small' : Stage.Bounded g h t
  keep : StableAt N c R
  keep' : StableAt N c S
  distinct : ∀ i, Distinct c (N.edge i) P S

abbrev Couple (m : ℕ) := Both (Point m) (Point m)

def Divided (N : Node m I) (g : Gauge K) (h : ℕ) (c : J)
    (P : Palette m J T K) (x : Fin m → K) (Q : Palette m J T K) (y : Fin m → K)
    (b : Couple m K) := ∃ R S, Midway N g h c P x Q y R b.1 S b.2

theorem midway_exists {w : Fin (count N.lower) → K}
    (hx : Stage.Bounded g h x) (hy : Stage.Bounded g h y)
    (hd : Diff N c P x Q y) (hw : Stage.Bounded g h w)
    (hf : Circuit.Outcome z (P.openAt x (points N.lower)) (shelter N c e.1)
      ((against c P Q).openAt y (points N.lower)) (secure N c e.2.1 e.2.2) w) :
    Divided N g h c P x Q y (patch x (points N.lower) w,patch y (points N.lower) w) := by
  obtain ⟨U,hu,he⟩ := Palette.holds _ hf.2.1
  obtain ⟨V,hv,hf'⟩ := Palette.holds _ hf.2.2
  have hh : Clear (against c P (Q.moved V)).read (secure N c e.2.1 e.2.2) := hf'
  obtain ⟨hs,hj⟩ := secured hd.left hh
  exact ⟨P.moved U,Q.moved V,⟨U,hu,rfl⟩,⟨V,hv,rfl⟩,
    Within.patch x N.lower w,Within.patch y N.lower w,
    (bisect N.axes).same_right hd.within w,
    bounded_patch _ hw hx,bounded_patch _ hw hy,sheltered he,hs,hj⟩


def divide (E : Engine d m J) (Z : Code A (Point d)) (N : Node m I) (c : J)
    (q r : Desk A m J T (count N.area)) (e : Marks m I) : Code A (Couple m) :=
  let q' := q.narrow N.lower_in
  let r' := r.narrow N.lower_in
  let σ := points N.lower
  .keep (Desk.align E Z (1024*N.mass) σ q' (shelter N c e.1)
    (tint c q' r') (secure N c e.2.1 e.2.2))
    (.pair ((q'.pull .fst).masked σ .snd) ((r'.pull .fst).masked σ .snd))

variable [DecidableEq K] [Fintype J]

theorem divide_ok (hE : Rated E L) (hL : Limits L h) (hz : Alphabet g L Z a z)
    (hp : Loaded g L n q a P x (points N.area)) (hq : Loaded g L v r a Q y (points N.area))
    (hx : Stage.Bounded g h x) (hy : Stage.Bounded g h y)
    (hd : Diff N c P x Q y) (he : Marked N c P Q e)
    (hs : count N.area ≤ L.size) (hu : 1024*N.mass ≤ L.length) :
    Runs g (divide E Z N c q r e) a (Divided N g h c P x Q y)
      ((1024*N.mass+9)*L.rate) L.peak := by
  have hi := N.lower_in.count_le
  have hl := hp.narrow N.lower_in
  have hr := hq.narrow N.lower_in
  have hv := N.width
  have hk := hl.suited.align (Suited.tint c hl hr) hE hz (hi.trans hs)
    (u := 1024*N.mass) (by omega) hu ((shelter_size ..).trans (by omega))
    (secure_size ..) he.1 he.2
  obtain ⟨w,hw,hf⟩ := hk
  have hb := hf.bounded hz.grid
  have ha : Cost g (.snd : Code (Both A (Point (count N.lower))) _) (a,w) w 0 L.height :=
    Cost.snd _ (fun i => (hb i).trans hE.alpha)
  have hy' : Stage.Bounded g h w := fun i => (hb i).trans hL.low
  have h₁ := (hl.desk.before (B := Point (count N.lower)) w).masked (points N.lower) ha
  have h₂ := (hr.desk.before (B := Point (count N.lower)) w).masked (points N.lower) ha
  have ht := keep_meets hw (pair_meets h₁.run h₂.run)
  refine ⟨_,ht.weaken ?_ (by have := hE.height_le; omega),midway_exists hx hy hd hy' hf⟩
  have hq : L.tax (1024*N.mass) ≤ (1024*N.mass+1)*L.rate := min_le_left _ _
  have := hE.affordable
  rw [Nat.add_mul] at hq ⊢
  omega

end Rank2.Forest.Secant
