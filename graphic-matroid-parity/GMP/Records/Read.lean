import GMP.Cords

/-!
# Combining observations of one read-only order

The first result of a paired observation is saved while the
second runs. Both calls return the rank data to the caller.
-/

namespace GMP.Records

open GMP.Queries.Digit (Bit)
open GMP.Cost GMP.Near.Fixed GMP.Tour GMP.Reduction.ArrayCode
open GMP.Queries GMP.Cords
open GMP.Queries.Anchor (Tuple tokens)
open GMP.Queries.Tracks (Pairs)
open GMP.Panels.Dispatch (Request Keys)
open GMP.Plugs (Record)

variable {i j n m c d k L : ℕ} {p q : Pairs} {v : Tracks.Rays}
  {a b : Bool} {pos rot : ℕ → ℕ} {G : Instance (Fin n) (Fin m)}
  {E W X Y Z U V : Type} {reader : E → Digit} {f : Digit}

def Observes (reader : E → Digit) (g : Digit → X → Run Y) :=
  Checked Bit (fun z : E × X => keep z.1 (g (reader z.1) z.2))

variable {g : Digit → X → Run Y} {h : Digit → U → Run V}

def join (g : Digit → X → Run Y) (h : Digit → U → Run V) (f : Digit) (z : X × U) :=
  Cost.bind (g f z.1) fun a =>
  Cost.bind (h f z.2) fun b =>
  ret (a,b)

theorem Observes.join (l : Observes reader g) (r : Observes reader h) :
    Observes reader (Records.join g h) := by
  have mv : Move Bit (fun z : E × X × U => (z.2.2,z.1,z.2.1)) := by certify_cost
  have next : Move Bit (fun z : U × E × Y => (z.2.2,z.2.1,z.1)) := by certify_cost
  have out : Move Bit (fun z : Y × E × V => (z.2.1,z.1,z.2.2)) := by certify_cost
  unfold Observes at *
  exact .pipe (.input mv (.frame l)) (.pipe (.input next (.frame r)) (.value out))

def done (g : Digit → X → Run Y) (post : Y → Run Z) (f : Digit) (x : X) :=
  Cost.bind (g f x) fun y => Cost.bind (post y) ret

theorem Observes.done (l : Observes reader g) {post : Y → Run Z} (r : Expr Bit post) :
    Observes reader (Records.done g post) := by
  have leave : Move Bit (fun z : E × Y => z.1) := by certify_cost
  unfold Observes at *
  exact .pipe l (checkedKeepMove (checkedKeepValue (r.input (.snd .arg))) leave)

def record (g : Digit → X → Run Y) (f : Digit) (z : W × X) :=
  let w := g f z.2
  ((z.1,w.1),w.2)

theorem Observes.record (l : Observes reader g) :
    Observes reader (Records.record (W := W) g) := by
  have mv : Move Bit (fun z : E × W × X => (z.2.1,z.1,z.2.2)) := by certify_cost
  have out : Move Bit (fun z : W × E × Y => (z.2.1,z.1,z.2.2)) := by certify_cost
  unfold Observes at *
  exact .input mv (.output (.frame l) out)

def run (reader : E → Digit) (prepare : E × W → Run X)
    (g : Digit → X → Run Y) (z : E × W) :=
  Cost.bind (prepare z) fun x => keep z.1 (g (reader z.1) x)

theorem Observes.run (l : Observes reader g) {prepare : E × W → Run X}
    (e : Expr Bit prepare) : Checked Bit (Records.run reader prepare g) := by
  have mv : Move Bit (fun z : (E × W) × X => (z.1.1,z.2)) := by certify_cost
  exact .bind e (.input mv l)

def point (f : Digit) (x : Rays.Ask ℕ) := f x.2

theorem point_checked (fetch : RankReader Bit reader) : Rays.Reads reader point := by
  have mv : Move Bit (fun z : E × Rays.Ask ℕ => (z.1,z.2.2)) := by certify_cost
  have out : Move Bit (fun z : (E × ℕ) × ℕ => (z.1.1,z.2)) := by certify_cost
  exact .input mv (.output fetch out)

end GMP.Records

/-!
# A crossing bit on a specified pair of row tokens

The operand on the right contains two pairs of column edges.
All twelve ranks are obtained by separate lookups.
-/

namespace GMP.Records

open GMP.Queries.Digit (Bit)
open GMP.Cost GMP.Near.Fixed GMP.Tour GMP.Reduction.ArrayCode
open GMP.Queries GMP.Cords
open GMP.Queries.Anchor (Tuple tokens)
open GMP.Queries.Tracks (Pairs)
open GMP.Panels.Dispatch (Request Keys)
open GMP.Plugs (Record)

variable {i j n m c d k L : ℕ} {p q : Pairs} {v : Tracks.Rays}
  {a b : Bool} {pos rot : ℕ → ℕ} {G : Instance (Fin n) (Fin m)}
  {E W X Y Z U V : Type} {reader : E → Digit} {f : Digit}

def four := Rays.twice (Rays.twice point)
def eight := Rays.twice four

abbrev Ask := Rays.Ask Pairs × Rays.Ask Tracks.Rays

def flag := done (join four eight) (Ranks.detect 2 3)

theorem flag_checked (fetch : RankReader Bit reader) : Observes reader flag := by
  have row : Observes reader four := (point_checked fetch).twice.twice
  have col : Observes reader eight := (point_checked fetch).twice.twice.twice
  exact (row.join col).done (Ranks.detect_expr 2 3)

theorem twice_at {x : Chord} (r : ReadsRank L c f pos)
    (bound : Anchor.Within 1 x L) :
    Rays.Accurate (Rays.twice point) f n x (Tracks.applyRanks pos 1 x) (c+c+2) := by
  change ∀ i ∈ [x.1,x.2], i < L at bound
  have one (j : ℕ) (h : j < L) : Rays.Accurate point f n j (pos j) c :=
    ⟨r.value _ h,r.price _ h⟩
  exact (one _ (bound x.1 (by simp))).twice (one _ (bound x.2 (by simp)))

theorem halves {u : Tuple (d+1)} (h : Anchor.Within (d+1) u L) :
    Anchor.Within d u.1 L ∧ Anchor.Within d u.2 L := by
  change ∀ i ∈ tokens d u.1 ++ tokens d u.2, i < L at h
  exact ⟨fun i hi => h i (List.mem_append_left _ hi),fun i hi => h i (List.mem_append_right _ hi)⟩

theorem four_at (r : ReadsRank L c f pos) (bound : Anchor.Within 2 p L) :
    Rays.Accurate four f n p (Tracks.applyRanks pos 2 p) (4*c+6) := by
  rw [show 4*c+6 = (c+c+2)+(c+c+2)+2 by omega]
  exact (twice_at r (halves bound).1).twice (twice_at r (halves bound).2)

theorem eight_at (r : ReadsRank L c f pos) (bound : Anchor.Within 3 v L) :
    Rays.Accurate eight f n v (Tracks.applyRanks pos 3 v) (8*c+14) := by
  rw [show 8*c+14 = (4*c+6)+(4*c+6)+2 by omega]
  exact (four_at r (halves bound).1).twice (four_at r (halves bound).2)

def checkCost (c : ℕ) := 12*c+24+Ranks.basic 1 3

theorem flag_spec (r : ReadsRank L c f pos) (l : Anchor.Within 2 p L)
    (u : Anchor.Within 3 v L) :
    (flag f ((n,p),n,v)).1 = decide (Cords.both pos p v ≠ 0) ∧
      (flag f ((n,p),n,v)).2 ≤ checkCost c := by
  obtain ⟨ll,a⟩ := four_at (n := n) r l
  obtain ⟨rr,b⟩ := eight_at (n := n) r u
  simp only [flag,done,join,Cost.bind,ret,ll,rr]
  constructor
  · apply Bool.eq_iff_iff.mpr
    erw [Ranks.detect_value 2 3,Tracks.apply_tokens pos 2 p,Tracks.apply_tokens pos 3 v,decide_eq_true_iff]
    rfl
  erw [Ranks.detect_cost 1 3]
  unfold checkCost
  omega

end GMP.Records
