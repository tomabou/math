import Rank2.Merge.Rope
import Rank2.Fast.Hit

/-! A nonvanishing test for a word of constant-width polynomial matrices. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Fast Polynomial Code
variable {P : ℕ[X]}
variable {D e : ℝ} {Q : ℕ[X]}

def factor (r k : ℕ) (D e : ℝ) : ℝ :=
  8 + (r+1:ℝ)*(r+1:ℝ)*((r+1:ℝ)*(4+D*(k:ℝ)^e+2)+2*k*(5*(r+1:ℝ)+1+2)+2)

theorem cross_bound (he : 1 < e) (hn : 0 < n) (hu : (u:ℝ) ≤ D*((k*n:ℕ):ℝ)^e) :
    8*(n:ℝ)+(crossW r (k*n) u:ℝ) ≤ factor r k D e * (n:ℝ)^e := by
  have hy := growing he.le hn
  have hz : (1:ℝ) ≤ (n:ℝ)^e := le_trans (by exact_mod_cast hn : (1:ℝ) ≤ n) hy
  unfold crossW dotW factor
  push_cast
  have hd := mul_scale hu
  let y := (n:ℝ)^e
  calc
    _ ≤ 8*y+((r:ℝ)+1)*((r:ℝ)+1)*(((r:ℝ)+1)*(4*y+D*(k:ℝ)^e*y+2*y)+
        2*(k*y)*(5*((r:ℝ)+1)+1+2)+2*y) := by
      unfold y
      gcongr <;> linarith
    _ = _ := by unfold y; ring

theorem ropes (r : ℕ) (he : 1 < e) (hD : 0 < D) (hk : 0 < k) :
    ∃ U : ℝ, 0 < U ∧ ∀ d P, Family d e D P → ∀ n, Dyad n →
      ∃ (p : Rope d r k n) (w : ℕ), BuildsRope p w P ∧ (w:ℝ) ≤ U*(n:ℝ)^e := by
  obtain ⟨U,hu,hbase,hstep⟩ := dilation he (by norm_num : (0:ℝ) < 2)
    (show 0 < factor r k D e by unfold factor; positivity)
  refine ⟨U,hu,fun d P hf n hn => ?_⟩
  refine dyadic (X := fun n => ∃ (p : Rope d r k n) (w : ℕ), BuildsRope p w P ∧
    (w:ℝ) ≤ U*(n:ℝ)^e) ?_ ?_ hn
  · exact ⟨_,_,singleton_ok d r k P,by simpa using hbase⟩
  · intro m hm ih
    obtain ⟨p,w,hp,hw⟩ := ih
    obtain ⟨q,u,hq,hu⟩ := hf (k*m) (Nat.mul_pos hk hm.pos)
    refine ⟨_,_,join_ok hm hp hq,le_trans ?_ (hstep m)⟩
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hw,cross_bound (r:=r) he hm.pos hu]

def nonzero (hn : 0 < m) (hd : m ≤ d) (p : Rope d r k n) (q : Down d m) :
    Code (Chain d r k n) Scalar :=
  (.pair .fst (p.seq ((atIdx .arg (0,0)).seq (reshape m .arg))) :
    Code (Chain d r k n) (SeriesIn d m)).seq (hit hn hd q)

def nonzeroH (P Q : ℕ[X]) (b r k n m h : ℕ) :=
  topH P b r k n h + (H r k n h+2) + Q.eval (b+m+(b+(H r k n h+2)))

theorem nonzero_ok (hn : Dyad n) (hm : 0 < m) (hd : m ≤ d) (hs : k*n ≤ m)
    {p : Rope d r k n} {q : Down d m} (hp : BuildsRope p w P) (he : Evaluates q v Q)
    [DecidableEq K] {z : Fin d → K} (hz : Stage.Alphabet g b z)
    {a : Fin n → Tile r k K} (ha : ∀ i, Low g h (Tile r k) (a i))
    (h₀ : ribbon a 0 0 ≠ 0) :
    ∃ x, Meets ((nonzero hm hd p q).run (height g) (z,a)) x (w+v+12*m+5)
      (nonzeroH P Q b r k n m h) ∧ x ∈ Set.range z ∧ (ribbon a 0 0).eval x ≠ 0 := by
  have ht := hp K g b h z a hz ha
  have hc := ribbon_ok hn _ ha
  have hl := hc.short 0 0
  have hq := hc.bound 0 0
  let f := ribbon a 0 0
  have ha' : Meets ((Code.fst : Code (Chain d r k n) _).run (height g) (z,a)) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hb' : Meets ((Code.arg : Code (Point (k*n)) _).run (height g) (vec (k*n) f))
      (vec (k*n) f) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hi : Meets ((atIdx .arg (0,0) : Code (Tile r (k*n)) _).run (height g)
    (array (k*n) (ribbon a))) (vec (k*n) f) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ := (reshape_ok hb' (hq.vec _) (by omega) m).1
  unfold f at h₂
  rw [resize,hl.encode] at h₂
  obtain ⟨x,hx,hz',hy⟩ := hit_ok hm hd he hz (hq.vec m) (hl.mono hs) h₀
  exact ⟨x,(seq_meets (pair_meets ha' (seq_meets ht (seq_meets hi h₂))) hx).weaken
    (by omega) (by unfold nonzeroH; omega),hz',hy⟩

end Rank2.Merge
