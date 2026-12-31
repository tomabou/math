import Rank2.Internal.Absolute
import Rank2.Assembly.Compose

/-! Interface of the connected scalar test with a fixed output row,
and its reduction to the internal subroutine requested by the forest.
An arbitrary regular witness with polynomial working height suffices. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Transfer Pencil Polynomial
open Forest (Tree)
open Bridge

variable {m d k : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {h c N w H l t u G U R : ℕ} {z : Fin d → K}
    {a : Left m K} {B : Mid m K} {b : Right m K} {v : Fin m → K}
    {T : Tree (Support.all m)}
    {F : Book.Rebuild m k} {q : Storage.Avoid d m} {P Q : ℕ[X]}
    {f : Dense.Product m} {e : Dense.Inverter m} {D : Solver d m}

def WitnessResult (a : Left m K) (B : Mid m K) (b : Right m K)
    (s : Bool) (v : Fin m → K) : Prop :=
  (s = false ∧ Vanishes a B b (Support.all m) 0) ∨ (s = true ∧ Witness a B b v)

def WitnessCorrect (D : Solver d m) (w : ℕ) (P : ℕ[X]) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (c h : ℕ)
    (z : Fin d → K) (T : Tree (Support.all m))
    (a : Left m K) (B : Mid m K) (b : Right m K),
    Stage.Alphabet g c z → Small g h a → Small g h B → Small g h b →
    a = T.predicted B b → Safe T B b →
    ∃ s v, Cost g D (z,T.parent,a,B,b) (s,v) w (P.eval (c+h+d+m)) ∧
      WitnessResult a B b s v

def WitnessSpeed (ε : ℝ) : Prop :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d m : ℕ, c * width m ^ 2 ≤ d → ∃ (q : Solver d m) (w : ℕ),
      WitnessCorrect q w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^(5/2+ε)

namespace Bridge

abbrev Switch (d m : ℕ) := Both (Input d m) (Both Flag (Point m))

def wrap (p : Code (Storage.Lead d m) (Point m)) :
    Code (Switch d m) (Both Flag (Point m)) :=
  .cond (.seq .snd .fst)
    (.pair (.flag true) (.seq (.pair .fst (.seq .snd .snd)) p))
    (.pair (.flag false) (Scene.zero m))

def combine (D : Solver d m) (p : Code (Storage.Lead d m) (Point m)) : Solver d m :=
  .keep D (wrap p)

def combineW (m R w : ℕ) := R+(1+(1+(w+m*3)))

def inputH (c h r : ℕ) := max (c+2) (max h r)

def combineH (c h r a : ℕ) := max (inputH c h r) a

theorem zero_point (g : Gauge K) (y : Switch d m K) :
    Cost g (Scene.zero m) y (0 : Fin m → K) (m*3) 2 := by
  have h₀ := Cost.table (p := fun _ : Fin m => (Code.lit false : Code (Switch d m) _))
    (v := (0 : Fin m → K)) (fun _ => Cost.lit g y false)
  rw [Fintype.card_fin] at h₀
  exact h₀

theorem wrap_ok {p : Code (Storage.Lead d m) (Point m)} {s : Bool} {r : ℕ}
    (hz : Stage.Alphabet g c z) (ha : Small g h a) (hB : Small g h B)
    (hb : Small g h b) (he : a = T.predicted B b)
    (hv : Stage.Bounded g r v) (hr : WitnessResult a B b s v)
    (hp : Witness a B b v → ∃ x, Cost g p ((z,T.parent,a,B,b),v) x w H ∧
      Stage.Bounded g (4*c+20) x ∧ Answer T B b x) :
    ∃ x, Cost g (wrap p) ((z,T.parent,a,B,b),s,v) (s,x)
      (1+(1+(w+m*3))) (combineH c h r H) ∧
      Stage.Bounded g (4*c+20) x ∧ Result T B b s x := by
  let X : Input d m K := (z,T.parent,a,B,b)
  have hc := (Peek.snd (A := Input d m) (B := Both Flag (Point m)) g X (s,v)).left.cost
    (h := 0) trivial
  have hm : c+2 ≤ inputH c h r ∧ h ≤ inputH c h r ∧ r ≤ inputH c h r := by unfold inputH; omega
  let R := Code.pair (Code.flag true) (Code.seq (Code.pair .fst (.seq .snd .snd)) p :
    Code (Switch d m) (Point m))
  let L : Code (Switch d m) (Both Flag (Point m)) := .pair (.flag false) (Scene.zero m)
  have hn : ∃ x, Cost g (if s then R else L) (X,s,v) (s,x) (1+(w+m*3))
      (combineH c h r H) ∧ Stage.Bounded g (4*c+20) x ∧ Result T B b s x := by
    rcases hr with ⟨rfl,hv'⟩ | ⟨rfl,hv'⟩
    · have hx := zero_point g ((X,false,v) : Switch d m K)
      have hh := (Cost.flag (A := Switch d m) g (X,false,v) false).pair hx
      rw [he] at hv'
      exact ⟨_,hh.weaken (by omega) (by unfold combineH; omega),
        fun i => Nat.le_trans (hx.low i) (by omega),.inl ⟨rfl,hv'⟩⟩
    · obtain ⟨x,hx,hb',he'⟩ := hp hv'
      have hl : Low g (inputH c h r) (Input d m) X :=
        ⟨hz.2.mono (by omega),fun _ => trivial,ha.mono hm.2.1,hB.mono hm.2.1,hb.mono hm.2.1⟩
      have ht := Cost.fst (D := Both Flag (Point m)) hl (true,v)
      have hvv := (Peek.snd (A := Input d m) (B := Both Flag (Point m))
        g X (true,v)).right.cost (h := r) hv
      have hh := (Cost.flag (A := Switch d m) g (X,true,v) true).pair ((ht.pair hvv).seq hx)
      exact ⟨_,hh.weaken (by omega) (by unfold combineH; omega),hb',.inr ⟨rfl,he'⟩⟩
  obtain ⟨x,hx,hb',he'⟩ := hn
  exact ⟨x,(Cost.cond hc hx).weaken (by omega) (by omega),hb',he'⟩

def totalH (P Q : ℕ[X]) (m k c h d N H G U : ℕ) :=
  let r := Q.eval (c+h+d+m)
  combineH c h r (absoluteH P m k c (inputH c h r) N H G U)

theorem combine_ok {J : ℕ[X]}
    (hD : WitnessCorrect D R Q)
    (hf : MM.Valid f t G) (he : Elim.Gauss e u (4*N) U)
    (hi : m*2+1 ≤ N)
    (hF : MM.Valid F w H) (hq : Fast.Avoids q l P)
    (hk : k*2 ≤ N) (hk' : 0 < k) (r₀ : Fin m) (hd : Scene.trials m ≤ d)
    (hj : ∀ c h, totalH P Q m k c h d N H G U ≤ J.eval (c+h+d+m)) :
    Correct (combine D (absolute F q hk' f e r₀ hd))
      (combineW m R (absoluteW m k l w t u)) J := by
  intro K _ _ g c h z T a B b hz ha hB hb heq hs
  obtain ⟨s,v,hv,hr⟩ := hD K g c h z T a B b hz ha hB hb heq hs
  let r := Q.eval (c+h+d+m)
  have hm : c+2 ≤ inputH c h r ∧ h ≤ inputH c h r ∧ r ≤ inputH c h r := by unfold inputH; omega
  have hw : Stage.Bounded g r v := hv.low.2
  obtain ⟨x,hx,hx',he'⟩ := wrap_ok hz ha hB hb heq hw hr (fun h =>
    absolute_ok hf he hi (ha.mono hm.2.1) (hB.mono hm.2.1) (hb.mono hm.2.1)
      hm.1 (hw.mono hm.2.2) hz hs heq h hF hq hk hk' r₀ hd)
  have hh : r ≤ totalH P Q m k c h d N H G U := hm.2.2.trans (le_max_left _ _)
  exact ⟨s,x,(hv.keep hx).run.weaken le_rfl (max_le (hh.trans (hj c h)) (hj c h)),hx',he'⟩

end Bridge
end Rank2.Internal
