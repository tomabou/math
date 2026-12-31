import Rank2.Forest.LeadRoute

/-! One pair may need two independent probes and coefficients.
Returning both makes an epoch record usable after a contraction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.PairScan
open Internal Circuit Code Run

variable {m : ℕ} {J K : Type} [Field K] [DecidableEq K]
    {D S : Support m} {T : Tree S} {u v : Fin m}
    {a : Left m K} {b : Right m K} {C : Mid m K} {R : Matrix (Line m) J K}
    {A : Wire} {g : Gauge K} {x : A K} {w h n : ℕ}
    {z : Sample A m (Option J)} {c : Trio J} {G : Guide m J}
    {q : Bank A Unit (Line m)} {L : Lead m J}


def picks : List Pick :=
  [none,some false,some true].flatMap (fun i =>
    [false,true].flatMap (fun j =>
      [false,true].flatMap (fun k =>
        [.direct,.diagonal,.mixed,.cubic,.quartic].map (fun t : Tag => (i,j,k,t)))))

@[simp] theorem mem_picks (i : Pick) : i ∈ picks := by
  have ha : i.1 ∈ [none,some false,some true] := by
    rcases i.1 with _|(_|_) <;> simp
  have hb (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  have ht (a : Tag) : a ∈ [.direct,.diagonal,.mixed,.cubic,.quartic] :=
    by cases a <;> simp
  exact List.mem_flatMap.mpr ⟨i.1,ha,List.mem_flatMap.mpr ⟨i.2.1,hb _,
    List.mem_flatMap.mpr ⟨i.2.2.1,hb _,List.mem_map.mpr ⟨_,ht _,rfl⟩⟩⟩⟩

def one (z : Sample A m (Option J)) (c : Trio J) (u v : Fin m) :
    Select A (Mark J u v) :=
  (Flow.choose (fun p => z.flag (target (mark c u v p))) picks).bind
    fun p => .label (mark c u v p)

theorem one_hit (hz : z.Ready g x a C (augmented R b) w h)
    (hm : Miss a C b R c u v) :
    Selects g (one z c u v) x (Failed a C b R) (work w) (Sample.peak h) := by
  obtain ⟨p,hp⟩ := choices hm
  have hcard : picks.length = 60 := by decide
  rw [work,← hcard]
  refine Selects.map (Selects.pick
    (fun p => let y := mark c u v p
              Tag.coeff a C (actual (augmented R b) y.c) y.i y.j y.tag ≠ 0)
    (fun q _ => Sample.flag_ok hz _) ⟨p,by simp,hp⟩) ?_
  exact fun _ he => he.2

def two (D S : Support m) (z : Sample A m (Option J)) (G : Guide m J) :
    Select A (Memo J D S) :=
  if e : S G.i = true ∧ D G.i = true ∧ D G.j = true then
    (one z G.probes G.i G.j).bind fun f =>
      (one (masked z S) G.probes G.i G.j).bind fun p =>
        .label ⟨G.i,G.j,e.1,e.2.1,e.2.2,f,p⟩
  else .fail

theorem two_hits (hd : Double D S a C b R G)
    (hz : z.Ready g x a C (augmented R b) w h) (hw : 1 ≤ w) (hh : 2 ≤ h) :
    Selects g (two D S z G) x (Saved a C b R) (2*work w) (Sample.peak h) := by
  have he : S G.i = true ∧ D G.i = true ∧ D G.j = true := ⟨hd.first,hd.left,hd.right⟩
  rw [two,dite_eq_left he,two_mul]
  refine ((one_hit hz hd.raw).bind (v := work w) (b := Sample.peak h) ?_).weaken
    le_rfl (max_le le_rfl le_rfl)
  intro f hf
  exact (one_hit (masked_ready S hz hw hh) hd.masked).map fun _ hp => ⟨hf,hp⟩

def hit (D : Support m) (T : Tree S) (z : Sample A m (Option J))
    (q : Bank A Unit (Line m)) (n : ℕ) (L : Lead m J) :
    Select A (Memo J D S) :=
  (Lead.route T z.a q n L).bind (two D S z)

theorem hit_ok (hm : L.Valid D T a C b R) (hd : Inside S D) (hl : Live S b)
    (ho : T.Oriented C b) (hz : z.Ready g x a C (augmented R b) w h)
    (hq : Delivers g q x (T.predicted C b) w h)
    (hw : 1 ≤ w) (hh : 2 ≤ h) (hn : m ≤ 2^n) :
    Selects g (hit D T z q n L) x (Saved a C b R) (captureW n w) (Sample.peak h) :=
  ((Lead.routed hm hd hl ho hz.row hq hn).bind fun _ hd' =>
    two_hits hd' hz hw hh).weaken le_rfl (by unfold Sample.peak; omega)

end Rank2.Forest.PairScan
