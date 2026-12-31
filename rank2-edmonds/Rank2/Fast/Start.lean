import Rank2.Fast.Scaled

/-! Initializing the root of the scaled tree. The first inverse
computation uses the same fixed-length multiplier at every iteration. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
variable {p q r : K[X]}
open Code

def prepare (r : Tree d 2 n) (q : InvProc d n) : InvProc d n :=
  (make r).keep ((.pair (.seq .fst .fst) (fetch .snd (initial n)) :
    Code (Both (SeriesIn d n) (Point (2*n))) _).seq q)

def inputBits (P : ℕ[X]) (b n h : ℕ) :=
  nodeBits P b n h + invBits P b n (nodeH n h)

variable [DecidableEq K] {z : Fin d → K} {x a : Fin n → K} {r' : Tree d 2 n}
    {q' : InvProc d n} {f : Conv d n}

theorem prepared (hr : Builds r' u P) (hq : Approximates q' w t P)
    (hn : 2^t = n) (hz : Stage.Alphabet g b z) (hx : Stage.Bounded g h x) :
    ∃ r, Meets ((prepare r' q').run (height g) (z,x)) (vec n r) (18*n+u+invTime n w t)
      (inputBits P b n h) ∧ Packed g (sizeB n (nodeH n h) n) r ∧
        Agree n (kernel x*r) 1 := by
  obtain ⟨hm,hp⟩ := make_ok hr ⟨t,hn.symm⟩ hz hx
  obtain ⟨r,hq,hb,he⟩ := hq K g b _ z _ hz hp (kernel_one _)
  rw [hn] at hb he
  let y : Both (SeriesIn d n) (Point (2*n)) K := ((z,x),vec (2*n) (kernel x))
  have h₀ : Meets ((.seq .fst .fst : Code (Both (SeriesIn d n) (Point (2*n))) _).run
      (height g) y) z 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Meets ((Code.snd : Code (Both (SeriesIn d n) (Point (2*n))) _).run
      (height g) y) (vec (2*n) (kernel x)) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((fetch .snd (initial n) : Code (Both (SeriesIn d n) (Point (2*n))) _).run
      (height g) y) (vec n (kernel x)) (n*4) 0 := fetch_ok h₁ (initial n)
  exact ⟨r,(keep_meets hm (seq_meets (pair_meets h₀ h₂) hq)).weaken
    (by omega) (by unfold inputBits; omega),hb,he⟩

def start (r : Tree d 2 n) (q : InvProc d n) (f : Conv d n) : Down d n :=
  (.pair .fst (.pair (fetch (.seq .snd .snd) Fin.rev)
    (.seq (.pair .fst (.seq .snd .fst)) (prepare r q))) : Code (Args d n) _).seq (lower f)

def first (n h : ℕ) := h*n+sizeB n (nodeH n h) n+n

def startBits (P : ℕ[X]) (b n h : ℕ) :=
  inputBits P b n h + P.eval (b+n+(first n h+2))

theorem start_ok (hr : Builds r' u P) (hq : Approximates q' w t P)
    (hf : Multiplies f w P) (hn : 2^t = n) (hz : Stage.Alphabet g b z)
    (hx : Stage.Bounded g h x) (ha : Stage.Bounded g h a) :
    ∃ p : K[X], Meets ((start r' q' f).run (height g) (z,x,a))
      (slice n n p) (26*n+u+invTime n w t+w) (startBits P b n h) ∧
        Agree n (p*kernel x) (back a) ∧ Packed g (first n h) (poly (slice n n p)) := by
  obtain ⟨r,hv,hb,he⟩ := prepared hr hq hn hz hx
  have hh : Packed g (h*n) (back a) := packed_vec (fun i => ha i.rev)
  let p := cut n (back a*r)
  let y : Args d n K := (z,x,a)
  have h₀ : Meets ((Code.fst : Code (Args d n) _).run (height g) y) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₁ : Meets ((.seq .snd .fst : Code (Args d n) _).run (height g) y) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((.seq .snd .snd : Code (Args d n) _).run (height g) y) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₃ := fetch_ok h₂ Fin.rev
  have h₄ := lower_ok hf hz (hh.mono (show h*n ≤ first n h by unfold first; omega))
    (hb.mono (show _ ≤ first n h by unfold first; omega))
  rw [back,vec_poly] at h₄
  have h₅ := pair_meets h₀ (pair_meets h₃ (seq_meets (pair_meets h₀ h₁) hv))
  refine ⟨p,?_,?_,?_⟩
  · have hs : slice n n p = vec n p := by funext i; simp [slice,vec]
    rw [hs]
    exact (seq_meets h₅ h₄).weaken (by omega) (by unfold startBits; omega)
  · apply ((agree_cut _ _).mul_right _).trans
    rw [mul_assoc,mul_comm r]
    simpa only [mul_one] using he.mul_left (back a)
  · have hs : slice n n p = vec n p := by funext i; simp [slice,vec]
    rw [hs,(cut_short _ _).encode]
    exact hh.low_product hb n

end Rank2.Fast

