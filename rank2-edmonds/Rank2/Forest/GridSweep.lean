import Rank2.Forest.GridPanel

/-! A square-root schedule for the sweep. No dynamic sorting or
dependent-size array is used to construct the panels. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Matrix Pencil Transfer Internal Large Large.Scheme Run Code Forest.Thin

variable {K : Type} [Field K] [DecidableEq K] {m N w H G b n v c d a : ℕ}
    {x t : Fin m → K} {B : Mid m K} {α : K} {g : Gauge K}

theorem panels_ok (u : Scheme N w H G) (s : Scheme n v c d)
    (l : List (Finset (Fin m))) (hl : ∀ T ∈ l, T.card ≤ a)
    (hm : Fintype.card (Line m) ≤ N) (hk : 2*a ≤ n) (hB : Small g b B)
    (ha : Third α) (hb : 2 ≤ b) (hc : height g α ≤ b)
    (ht : Stage.Bounded g b t) (hx : Stage.Bounded g b x) (hr : regular B (scales (x-t))) :
    ∃ y, Meets ((Code.loop (panel u s) l).run (height g) ((B,t,α),x)) ((B,t,α),y)
      (l.length*(7*w+a*moveW v)) (panelH N H G n c d b) ∧ Stage.Bounded g b y ∧
      regular B (scales (y-t)) ∧ Progress α x y ∧ (∀ i ∈ Forest.Thin.total l, Allowed α (y i)) := by
  induction l generalizing x with
  | nil => exact ⟨x,⟨rfl,Nat.zero_le _,Nat.zero_le _⟩,hx,hr,Progress.refl ..,by simp [Forest.Thin.total]⟩
  | cons T l ih =>
    have hj := hl T (by simp)
    have hk' : Fintype.card (Line T.card) ≤ n := by simp;omega
    obtain ⟨z,he,hz,hd,hp,hy⟩ := panel_ok u s T hm hk' hB ha hb hc ht hx hr
    obtain ⟨y,hi,hy',hd',hp',hs⟩ :=
      ih (fun _ h => hl _ (List.mem_cons_of_mem _ h)) hz hd
    refine ⟨y,?_,hy',hd',hp.trans hp',?_⟩
    · rw [Code.loop,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact (seq_meets he hi).weaken
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _) _)
        (max_le le_rfl le_rfl)
    · intro i h
      rcases Finset.mem_union.mp h with hu|hv
      · exact hp'.kept i (hy i hu)
      · exact hs i hv

def side (m : ℕ) := Nat.sqrt (width m)+1

def panelOrder (m : ℕ) : List (Finset (Fin m)) :=
  portions (side m) (side m) (List.finRange m)

theorem panelOrder_spec (m : ℕ) : Forest.Thin.total (panelOrder m) = Finset.univ ∧
    (panelOrder m).length ≤ side m ∧ ∀ T ∈ panelOrder m, T.card ≤ side m := by
  have h : width m < side m * side m := Nat.lt_succ_sqrt _
  obtain ⟨hu,hl,ht,_⟩ := apportioned (n:=side m) (d:=side m) (List.finRange m)
    (by rw [List.length_finRange]; unfold width at h; omega)
  exact ⟨hu.trans (by ext; simp),hl.le,ht⟩

theorem panelOrder_disjoint (m : ℕ) : (panelOrder m).Pairwise Disjoint :=
  Forest.Thin.disjoint _ (List.nodup_finRange m) _ _

theorem schedule (m : ℕ) : ∃ l : List (Finset (Fin m)), Forest.Thin.total l = Finset.univ ∧
    l.length ≤ side m ∧ ∀ T ∈ l, T.card ≤ side m :=
  ⟨panelOrder m,panelOrder_spec m⟩

def sweep (u : Scheme N w H G) (s : Scheme n v c d) (m : ℕ) :
    Code (Frame m m) (Point m) := (Code.loop (panel u s) (panelOrder m)).seq .snd

def sweepW (m w v : ℕ) := side m * (7*w + side m * moveW v)

theorem sweep_ok (u : Scheme N w H G) (s : Scheme n v c d)
    (hm : Fintype.card (Line m) ≤ N) (hk : 2*side m ≤ n) (hB : Small g b B)
    (ha : Third α) (hb : 2 ≤ b) (hc : height g α ≤ b)
    (ht : Stage.Bounded g b t) :
    ∃ y, Meets ((sweep u s m).run (height g) ((B,t,α),t)) y (sweepW m w v)
      (panelH N H G n c d b) ∧ Stage.Bounded g b y ∧
      regular B (scales (y-t)) ∧ Progress α t y ∧ (∀ i, Allowed α (y i)) := by
  have hr : regular B (scales (t-t)) := by simp [Bridge.scale_zero,regular]
  obtain ⟨he,hl,hd⟩ := panelOrder_spec m
  obtain ⟨y,hq,hy,hg,hp,hu⟩ := panels_ok u s _ hd hm hk hB ha hb hc ht ht hr
  rw [he] at hu
  have hv : Meets ((.snd : Code (Frame m m) _).run (height g) ((B,t,α),y)) y 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨y,(seq_meets hq hv).weaken ?_ (by omega),hy,hg,hp,fun i => hu i (Finset.mem_univ i)⟩
  rw [Nat.add_zero]
  exact Nat.mul_le_mul_right _ hl

end Rank2.Triple
