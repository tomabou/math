import Rank2.OnlineMeso.Plans
import Rank2.Meso.Band

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineMeso
open Online Internal Meso Polynomial PivotLocal OnlinePivot
variable {m d k L c a b : ℕ} {A B : Wire}
variable {n p i j l w u t v h z N C R b' D₀ Q G W T : ℕ} {K : Type}
  {q r : Stage d n p m} {P H : ℕ[X]} {ε α β γ δ D X Y : ℝ}
variable {U : UniformMM.Config} {F : Phase d n p m}


/-! The short-phase interface allows a logarithmic factor in the
reference-to-execution bound. Fold it into the *source* account by
evaluating a reference on the same input several times. The executable
runs the original procedure once and charges exactly its own work. -/
noncomputable def copies (q : Code A B) : ℕ → Code A B
  | 0 => q
  | i+1 => (q.pair (copies q i)).seq .fst

theorem copies_run [Field K] [DecidableEq K] (q : Code A B) (i : ℕ)
    (h : K → ℕ) (x : A K) :
    (copies q i).run h x =
      ⟨(q.run h x).val,(i+1)*(q.run h x).work,(q.run h x).peak⟩ := by
  induction i with
  | zero => simp [copies]
  | succ i ih =>
    simp only [copies,Code.run,ih,Run.bind,Run.pure,Nat.add_zero,Nat.max_self,Nat.max_zero]
    rw [Nat.succ_mul (i+1),add_comm]

theorem depth_meter (m : ℕ) : limit (m+1) = Meso.depth m+1 := by
  rw [limit,Meso.depth,width,Nat.add_comm 1 m]

noncomputable def priced (f : Plan) : Plan :=
  fun d n p m => copies (f d n p m) (Meso.depth m)

variable {f : Plan}

def pricedRun (f : Guard Plan) (e : Runs f.spec c a) : Executes (priced f.spec) c a :=
  fun d n p m => {
    run := (e d n p m).run
    same := (e d n p m).same
    ok := by
      intro K _ _ N h x y hx
      rw [priced,copies_run]
      have hr := (e d n p m).ok h hx
      have hw := Nat.le_mul_of_pos_left ((f.spec d n p m).run h y).work
        (Nat.succ_pos (Meso.depth m))
      refine ⟨hr.rep.mono (Nat.add_le_add_left hw _),hr.peak,hr.paid.extend ?_
        (Nat.add_le_add_left hw _)⟩
      simp only [Reset.meter,depth_meter,Nat.mul_assoc,le_refl]
  }

theorem pricedWarm (hε : 0 < ε) (h : Warm f (ε/2)) : Warm (priced f) ε := by
  obtain ⟨l,D,P,hD,hq⟩ := h
  obtain ⟨R,hR,hr⟩ := Meso.clock_bound hε
  refine ⟨l,R*D,P,by positivity,?_⟩
  intro d n p m hu
  obtain ⟨w,hf,hw⟩ := hq d n p m hu
  refine ⟨(Meso.depth m+1)*w,?_,?_⟩
  · intro K _ _ g b h z a s x hz ha hx hi
    obtain ⟨y,hy,hb,hj⟩ := hf K g b h z a s x hz ha hx hi
    rw [priced,copies_run]
    exact ⟨y,⟨hy.1,Nat.mul_le_mul_left _ hy.2.1,hy.2.2⟩,hb,hj⟩
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have ht := mul_le_mul (hr m) hw (Nat.cast_nonneg _) (by positivity)
  have hh : 0 < (width m:ℝ) := by unfold width;positivity
  exact ht.trans_eq (by
    rw [show (5/2:ℝ)+ε = ε/2+(5/2+ε/2) by ring, Real.rpow_add hh (ε/2)]
    ring)

end Rank2.OnlineMeso
