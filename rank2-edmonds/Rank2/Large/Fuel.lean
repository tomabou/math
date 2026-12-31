import Rank2.Large.Order
import Rank2.Large.Round

/-! The bounded potential guarantees termination within the allotted rounds. Every iteration starts again from an alphabet-valued assignment. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Numbered I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}
  {J' : Type} [Fintype J'] [Online.Address J'] [DecidableEq J'] {T : Instance m I J' K}
  {E : Matrix a.F I K} {x y t' : Fin m → K}
  {N w H : ℕ} {k : Scheme N w H G}
  {V : Wire} {ξ : V K}


namespace Fuel
open Flow

def next (d n p m : ℕ) : Code (Both (SearchInput d n p m) (Point m)) (SearchInput d n p m) :=
  .pair (.seq .fst .fst) (.pair (.seq .fst (.seq .snd .fst))
    (.pair (.seq .fst (.seq .snd (.seq .snd .fst))) .snd))

def run (u : Resources d m r G R Z) (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) :
    ℕ → Stage d n p m
  | 0 => .seq .snd (.seq .snd .snd)
  | i+1 => (Round.run u hi hj).keep.route fun f =>
    if f then (next d n p m).seq (run u hi hj i) else .snd

theorem run_ok (u : Resources d m r G R Z)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m)
    (ha : InputBound g b v₀) (ht : Stage.Bounded g b t) (hz : Stage.Alphabet g b z)
    (hb : 2 ≤ b) (s : Support m) (i : ℕ)
    (hf : 2304*r^3248 < potential v₀ s r t + i*r^2432) :
    ∃ t', Stage.Bounded g b t' ∧ Stage.Close v₀ s t' (534*r^3184) ∧
      Meets ((run u hi hj i).run (height g) (z,v₀,s,t)) t' (i*(23542*r^8768))
        (Round.peak G R Z d m r b) := by
  induction i generalizing t with
  | zero =>
    rw [zero_mul,add_zero] at hf
    exact False.elim ((not_lt_of_ge (potential_bound hi u.core.large u.core.length _ _ _)) hf)
  | succ i ih =>
    obtain ⟨t',f,ht',hd,hw⟩ := Round.run_ok u hi hj ha ht hz hb s
    let k : Bool → Code (Both (SearchInput d n p m) (Point m)) (Point m) := fun f =>
      if f then (next d n p m).seq (run u hi hj i) else .snd
    rw [run,Nat.succ_mul i,Nat.add_comm (i*_)]
    cases f with
    | false =>
      have hx : Meets ((k false).run (height g) ((z,v₀,s,t),t')) t' 0 0 :=
        ⟨rfl,le_rfl,le_rfl⟩
      exact ⟨t',ht',hd,(hw.keep.route (f := k) hx).weaken (by omega) (by omega)⟩
    | true =>
      rw [Nat.succ_mul i] at hf
      change potential v₀ s r t + r^2432 ≤ potential v₀ s r t' at hd
      obtain ⟨x,hx,hc,hr⟩ := ih ht' (by omega)
      have hn : Meets ((next d n p m).run (height g) ((z,v₀,s,t),t')) (z,v₀,s,t') 0 0 :=
        ⟨rfl,le_rfl,le_rfl⟩
      exact ⟨x,hx,hc,(hw.keep.route (f := k) (Code.seq_meets hn hr)).weaken
        (by omega) (by omega)⟩

def code (u : Resources d m r G R Z) (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) :
    Stage d n p m := run u hi hj (2305*r^816)

theorem code_ok (u : Resources d m r G R Z)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m)
    (ha : InputBound g b v₀) (ht : Stage.Bounded g b t) (hz : Stage.Alphabet g b z)
    (hb : 2 ≤ b) (s : Support m) :
    ∃ t', Stage.Bounded g b t' ∧ Stage.Close v₀ s t' (534*r^3184) ∧
      Meets ((code u hi hj).run (height g) (z,v₀,s,t)) t' (54264310*r^9584)
        (Round.peak G R Z d m r b) := by
  have hf : 2304*r^3248 < potential v₀ s r t + 2305*r^816*r^2432 := by
    rw [Nat.mul_assoc 2305,← pow_add,show 816+2432=3248 by decide]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 2304 < 2305)
      (pow_pos u.core.one _)) (Nat.le_add_left ..)
  obtain ⟨t',ht',hc,hh⟩ := run_ok u hi hj ha ht hz hb s _ hf
  have hw := ((Mono.power r 816).scale 2305).mul ((Mono.power r 8768).scale 23542)
  exact ⟨t',ht',hc,hh.weaken hw le_rfl⟩

end Fuel
end Rank2.Large.Batch
