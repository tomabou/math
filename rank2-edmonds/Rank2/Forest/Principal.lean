import Rank2.Forest.Catalogue
import Rank2.Forest.Depot

/-!
# Choosing the cheaper principal-block retrieval
For small components read the lazy entry table. For large components
recover a strip and copy out the required rows. The switch depends only
on the known sizes.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Inner
open Internal Bundle Circuit Component Code Run Polynomial

variable {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {a : A K} {m p k d w c h : ℕ} {cost : ℕ → ℕ} {C : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x : Fin m → K} {z : Fin d → K}
    {q : Depot A m (Channel p) Unit} {Z : Code A (Point d)} {B : Support m}
    {T : Tree B} {r : Catalogue d m} {D ε : ℝ} {P : ℕ[X]} {f : Fin p}

def slow (k w : ℕ) := matCost (k*2) (k*2) w
def fast (k : ℕ) (cost : ℕ → ℕ) := cost k + slow k 4
def retrieve (w : ℕ) (cost : ℕ → ℕ) (k : ℕ) := min (slow k w) (fast k cost)

def square (σ : Fin k → Fin m) :
    Code (Strips m k (Channel p)) (Mat (Line k) (Line k)) :=
  .matrix fun i j => .get .fst (atLine σ i) j

def principal (w : ℕ) (cost : ℕ → ℕ) (q : Depot A m (Channel p) Unit) (B : Support m) :
    Code A (Mat (Line (count B)) (Line (count B))) :=
  if slow (count B) w ≤ fast (count B) cost then .matrix (block q.base (points B))
  else .seq (q.showAt B) (square (points B))

theorem retrieved (hq : Delayed g q a (Board.place C R v u) x w h cost) (B : Support m) :
    Reads g (principal w cost q B) a (subB (points B) C) (retrieve w cost (count B)) h := by
  unfold principal retrieve
  split
  · next hw =>
    rw [min_eq_left hw]
    have he := (block_ok hq.base (points B)).pack
    simp only [Line,Fintype.card_prod,Fintype.card_fin] at he
    exact he
  · next hw =>
    rw [min_eq_right (le_of_not_ge hw)]
    let p₀ := Board.place C R v u
    have he : Delivers g (Code.get .fst) (strips p₀ (points B)) (p₀.leftStrip (points B))
        4 h :=
      Delivers.read (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩ (hq.measured.west _)
    have hs := (he.rows (atLine (points B)) id).pack
    simp only [Line,Fintype.card_prod,Fintype.card_fin] at hs
    exact (seq_meets (hq.get B) hs).weaken le_rfl (by omega)

def flag (w : ℕ) (cost : ℕ → ℕ) (Z : Code A (Point d)) (q : Depot A m (Channel p) Unit)
    (r : Catalogue d m) (T : Tree B) : Code A Flag :=
  test Z q.base T (points_cover B) (principal w cost q B)
    (r (count B) (Charge.count_le B)).tell

def expense (D ε : ℝ) (w : ℕ) (cost : ℕ → ℕ) (k : ℕ) :=
  fee D ε k w (retrieve w cost k)

def Uniform (r : Catalogue d m) (D ε : ℝ) (P : ℕ[X]) :=
  ∀ k hk, Certified (r k hk) D ε P

theorem flag_ok (hr : Uniform r D ε P) (hq : Delayed g q a (Board.place C R v u) x w h cost)
    (hz : Meets (Z.run (height g) a) z 0 0) (hg : Stage.Alphabet g c z)
    (hs : Bridge.Safe T C (R*v)) :
    ∃ e j, Meets ((flag w cost Z q r T).run (height g) a) e j (P.eval (c+h+d+m)) ∧
      j+1 ≤ expense D ε w cost (count B) ∧ SafeFail T C (R*v) e := by
  have hk := Charge.count_le B
  obtain ⟨n,Q,hQ,hn,hH⟩ := (hr _ hk).query w (retrieve w cost (count B)) c h
  obtain ⟨e,he,hf⟩ := decision (points_cover B) hq.base hz hg (retrieved hq B) hs hQ
  exact ⟨e,_,he.weaken le_rfl (hH.trans (eval_mono P (by omega))),hn,hf⟩

def produce (Z : Code A (Point d)) (q : Depot A m (Channel p) Unit)
    (r : Catalogue d m) (T : Tree B) (f : Fin p) :
    Flow A (fun _ : Defect (count B) => Point (count B)) :=
  let s := r (count B) (Charge.count_le B)
  search Z q.base T (points_cover B) f s.kernel s.showAt

def Issued (g : Gauge K) (c : ℕ) (T : Tree B) (C : Mid m K) (R : EntryTable m p K)
    (f : Fin p) (t : Defect (count B)) (y : Fin (count B) → K) :=
  Stage.Bounded g (4*c+20) y ∧
    Result (subTree T (points_cover B)) (subB (points B) C) (subR (points B) (actual R f)) t y

theorem produced (hr : Uniform r D ε P) (hq : Delayed g q a (Board.place C R v u) x w h cost)
    (hz : Meets (Z.run (height g) a) z 0 0) (hg : Stage.Alphabet g c z)
    (hf : Representative T C (R*v) R f)
    (hn : ¬Vanishes (T.predicted C (R*v)) C (R*v) B 0) :
    Arrives g (produce Z q r T f) a (Issued g c T C R f) (buildFee D ε (count B) w)
      (P.eval (c+h+d+m)) := by
  have hk := Charge.count_le B
  obtain ⟨M,N,W,F,G,n,Q,hK,hQ,ht,hH⟩ := (hr _ hk).build w c h
  exact (searched (points_cover B) hq.base hz hg hf hn hK hQ).weaken ht
    (hH.trans (eval_mono P (by omega)))

end Rank2.Forest.Inner
