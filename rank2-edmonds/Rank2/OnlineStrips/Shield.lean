import Rank2.OnlineFrame.Prepare
import Rank2.OnlineFrame.Room
import Rank2.OnlineFrame.Offices

/-! Instantiate a nonempty update from the three computed directories.
All logical sets of labels are replaced by constant-time accessor maps. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

open Forest.Space Forest.Frame.Padding Numbered
variable (s : Turn I J T) {y : Bank A I J} {z : Bank A (I ⊕ T) J}

variable [Fintype I] [Fintype J] [Fintype T] [Address I] [Address J] [Address T]
  [DecidableEq I] [DecidableEq J] [DecidableEq T]
  [Numbered T] [Listing T] [Numbered J] [Listing J] [Ranked T] [Ranked J]
  {r : Input A s.Past J}

@[macro_inline] def activeWith (g : Guard (Source A s)) (d : Offices s)
    (he : 0 < Fintype.card s.Next) (L : Labels s.Past J)
    (u : Inputs g.spec.r c b) (v : ∀ i j, EC (g.spec.y i j) c b) (w : ∀ i j, EC (g.spec.z i j) c b)
    (hc : 5*b+1600 ≤ c) (hj : Listing.fee J ≤ 32) (ht : Listing.fee T ≤ 16) :
    FF (s.update L g.spec.r g.spec.y g.spec.z) (c+64) (Fintype.card s.Next+143) := by
  letI := d.all.rows.number
  letI := d.all.list.listing
  letI := d.all.rows.ranked
  letI := d.added.rows.number
  letI := d.added.list.listing
  letI := d.added.rows.ranked
  letI := d.fresh.rows.number
  letI := d.fresh.list.listing
  letI := d.fresh.rows.ranked

  have hf : Listing.fee s.Steps ≤ 32 := by
    change 1+(Listing.fee T + 1+1)+1 ≤ 32
    omega
  let t := guarded s g (by rw [size_card];exact he) L u v w hc (show 1 ≤ 32 by decide) hj hf
  exact (expose readNames t).mono le_rfl (by rw [size_card])

@[macro_inline] def occupiedWith (g : Guard (Source A s)) (n d : ℕ) (q : Range s.Next)
    (he : 0 < Fintype.card s.Next)
    (hn : Fintype.card s.Next ≤ n) (hs : Address.span s.Next ≤ n)
    (hj : Fintype.card J ≤ n) (ht : Address.span J ≤ n)
    (hd : n ≤ d * Fintype.card J)
    (L : Labels s.Past J) (u : Inputs g.spec.r c b)
    (v : ∀ i j, EC (g.spec.y i j) c b) (w : ∀ i j, EC (g.spec.z i j) c b)
    (hc : 5*b+1600 ≤ c) (hf : Listing.fee J ≤ 32) (hx : Listing.fee T ≤ 16) :

    FF (s.update L g.spec.r g.spec.y g.spec.z) (c+64+160*d*limit n) 0 := by
  let t := fun _ : Unit => offices s q
  have hw := offices_cost s q n (by omega) hn hs hj ht
  have hr : (t ()).work ≤ 3*limit n*(n+1)*16384 :=
    hw.1.trans (by
      rw [show 3*limit n*(n+1)*16384 = 49152*limit n*(n+1) by ring]
      gcongr
      exact (by decide : 45000 ≤ 49152))
  let a := preload (P:=fun _ => True) t trivial hr hw.2
    (fun j _ => activeWith s g j he L u v w hc hf hx)
  exact absorb a (floor_cost s L he)
    (by have := forward_credits (he.trans_le hn) hd;omega)

@[noinline,nospecialize] def lead (g : Guard (Source A s)) (n d : ℕ) (q : Range s.Next)
    (he : 0 < Fintype.card s.Next)
    (hn : Fintype.card s.Next ≤ n) (hs : Address.span s.Next ≤ n)
    (hj : Fintype.card J ≤ n) (ht : Address.span J ≤ n)
    (hd : n ≤ d * Fintype.card J)
    (L : Labels s.Past J) (u : Inputs g.spec.r c b)
    (v : ∀ i j, EC (g.spec.y i j) c b) (w : ∀ i j, EC (g.spec.z i j) c b)
    (hc : 5*b+1600 ≤ c) (hf : Listing.fee J ≤ 32) (hx : Listing.fee T ≤ 16)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (a : Storage A K) :=
  (occupiedWith s g n d q he hn hs hj ht hd L u v w hc hf hx).run h a

@[noinline,nospecialize] def brief (g : Guard (Source A s)) (n d : ℕ) (q : Range s.Next)
    (he : 0 < Fintype.card s.Next)
    (hn : Fintype.card s.Next ≤ n) (hs : Address.span s.Next ≤ n)
    (hj : Fintype.card J ≤ n) (ht : Address.span J ≤ n)
    (hd : n ≤ d * Fintype.card J)
    (L : Labels s.Past J) (u : Inputs g.spec.r c b)
    (v : ∀ i j, EC (g.spec.y i j) c b) (w : ∀ i j, EC (g.spec.z i j) c b)
    (hc : 5*b+1600 ≤ c) (hf : Listing.fee J ≤ 32) (hx : Listing.fee T ≤ 16) :

    FF (s.update L g.spec.r g.spec.y g.spec.z) (c+64+160*d*limit n) 0 :=
  { run := fun h x => lead s g n d q he hn hs hj ht hd L u v w hc hf hx h x
    ok := (occupiedWith s g n d q he hn hs hj ht hd L u v w hc hf hx).ok
    same := (occupiedWith s g n d q he hn hs hj ht hd L u v w hc hf hx).same }

@[macro_inline] def attended (n d : ℕ) (q : Range s.Next)
    (he : 0 < Fintype.card s.Next)
    (hn : Fintype.card s.Next ≤ n) (hs : Address.span s.Next ≤ n)
    (hj : Fintype.card J ≤ n) (ht : Address.span J ≤ n)
    (hd : n ≤ d * Fintype.card J)
    (L : Labels s.Past J) (u : Inputs r c b)
    (v : ∀ i j, EC (y i j) c b) (w : ∀ i j, EC (z i j) c b)
    (hc : 5*b+1600 ≤ c) (hf : Listing.fee J ≤ 32) (hx : Listing.fee T ≤ 16) :

    FF (s.update L r y z) (c+64+160*d*limit n) 0 :=
  Guard.call (P:=fun g : Source A s => Inputs g.r c b →
      (∀ i j, EC (g.y i j) c b) → (∀ i j, EC (g.z i j) c b) →
      FF (s.update L g.r g.y g.z) (c+64+160*d*limit n) 0)
    (fun g u v w => brief s g n d q he hn hs hj ht hd L u v w hc hf hx)
    ⟨r,y,z⟩ u v w

end Rank2.OnlineFrame
