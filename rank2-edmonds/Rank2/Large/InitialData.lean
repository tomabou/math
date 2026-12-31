import Rank2.Large.Order
import Rank2.Large.Evaluate

/-! Read the live mask and evaluate the pencil for this round, using the actual input buffers. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}
  {J' : Type} [Fintype J'] [Online.Address J'] [DecidableEq J'] {T : Instance m I J' K}
  {E : Matrix a.F I K} {x y t' : Fin m → K}
  {N w H : ℕ} {k : Scheme N w H G}
  {V : Wire} {ξ : V K}


namespace InitialData
open Flow

def support (d n p m : ℕ) : Flow (SearchInput d n p m) (SearchInput d n p m)
    (Finset (Fin m)) :=
  (Flow.collectAll fun i => .atIdx (.seq .snd (.seq .snd .fst)) i).map List.toFinset

theorem support_ok (g : Gauge K) (z : Fin d → K) (v₀ : Data n p m K)
    (s : Support m) (t : Fin m → K) :
    Holds (support d n p m) (height g) (z,v₀,s,t) (z,v₀,s,t) (active s) (m*4) 0 := by
  let f : Code (SearchInput d n p m) (Mask m) := .seq .snd (.seq .snd .fst)
  have hr : Meets (f.run (height g) (z,v₀,s,t)) s 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hs := Flow.collectAll_spec (S := active s)
    (p := fun i => .atIdx f i) (fun i => ⟨s i,(active_iff s i).symm,atIdx_meets i hr⟩)
  have hh := hs.map List.toFinset
  rw [orderedPart_finset,Fintype.card_fin] at hh
  exact hh

def pack (d n p m : ℕ) : Code (SearchInput d n p m) (Evaluate.Input n p m) :=
  .pair (.seq (.seq .snd .fst) Pencil.stack) (.seq .snd (.seq .snd .snd))

def code (k : Scheme N w H G) (d n p : ℕ) (S : Finset (Fin m)) :
    Code (SearchInput d n p m) (Dual.Input d m (Fin n) (Fin p)) :=
  .pair .fst (.pair (.seq .snd (.seq .snd .snd))
    ((pack d n p m).seq (Evaluate.code k n p S)))

def bound (r G b : ℕ) := roof (r^3201) (r^3202) (G*(4*r^3201)) b 12

theorem pack_ok (g : Gauge K) (z : Fin d → K) (v₀ : Data n p m K)
    (s : Support m) (t : Fin m → K)
    (hN : 0 < N) (hi : n ≤ N) (hj : p ≤ N) (hm : Fintype.card (Line m) ≤ N) :
    Meets ((pack d n p m).run (height g) (z,v₀,s,t)) ((base v₀,Pencil.u v₀,v v₀),t)
      (26*(N*N)) 0 := by
  have hh : Meets (((Code.snd.seq .fst) : Code (SearchInput d n p m) _).run (height g)
      (z,v₀,s,t)) v₀ 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht : Meets (((Code.snd.seq (.seq .snd .snd)) : Code (SearchInput d n p m) _).run
      (height g) (z,v₀,s,t)) t 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  rw [line_size] at hm
  exact (pair_meets (Code.seq_meets hh (stack_meets g v₀ hN hi hj hm)) ht).weaken
    (by omega) le_rfl

theorem code_ok (u : Resources d m r G R Z) (ha : InputBound g b v₀)
    (ht : Stage.Bounded g b t) (hb : 2 ≤ b) (z : Fin d → K) (s : Support m)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) :
    ∃ e P, Elim.Pivot (atPoint v₀ s t) e P ∧
      (baseInstance v₀ s t P).Small g (bound r G b) ∧
      Meets ((code u.full d n p (active s)).run (height g) (z,v₀,s,t))
        (z,t,(baseInstance v₀ s t P).data) (38*r^7205) (bound r G b) := by
  have hn := u.core.terminal hi
  have hp := u.core.terminal hj
  have hv := pack_ok g z v₀ s t u.full.pos hn hp u.core.slots
  obtain ⟨e,P,hP,hD,hc⟩ := Evaluate.code_ok u.full ha ht hb s
    ((Fintype.card_fin _).le.trans hn) ((Fintype.card_fin _).le.trans hp) u.core.slots
  have hz : Meets ((Code.fst : Code (SearchInput d n p m) _).run (height g) (z,v₀,s,t))
      z 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht' : Meets (((Code.snd.seq (.seq .snd .snd)) : Code (SearchInput d n p m) _).run
      (height g) (z,v₀,s,t)) t 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hw := u.full.area
  exact ⟨e,P,hP,hD,(pair_meets hz (pair_meets ht' (Code.seq_meets hv hc))).weaken
    (by omega) (by unfold bound;omega)⟩

end InitialData
end Rank2.Large.Batch
